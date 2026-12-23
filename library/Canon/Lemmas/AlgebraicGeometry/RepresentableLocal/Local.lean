/-
Representability of a sheaf on schemes over a base is local on the base.
-/
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.Total
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Representability is local on the base

A Zariski sheaf on schemes over `T` whose restriction to each member of an open cover of `T` is
representable is representable, by a scheme over `T` with every property that is local at the
target and holds for the representing schemes over the cover.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.RepresentableLocal

variable {T : Scheme.{u}} {F : (Over T)ᵒᵖ ⥤ Type u} {U : Scheme.{u}} {j : U ⟶ T} {W : Over U}
  (e : ((Over.map j).op ⋙ F).RepresentableBy W)

/-- The map to the total presheaf classified by a representing scheme over a member of a cover. -/
def classifying : yoneda.obj W.left ⟶ total F :=
  yonedaEquiv.symm ⟨W.hom ≫ j, e.homEquiv (𝟙 W)⟩

/-- The value of the classifying map. -/
theorem classifying_app {S : Scheme.{u}} (a : S ⟶ W.left) :
    (classifying e).app (op S) a = (total F).map a.op ⟨W.hom ≫ j, e.homEquiv (𝟙 W)⟩ := rfl

/-- The classifying map is the base change of the member of the cover. -/
theorem isPullback_classifying :
    IsPullback (classifying e) (yoneda.map W.hom) (totalProj F) (yoneda.map j) := by
  refine IsPullback.of_forall_isPullback_app fun S ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨?_, fun a b h ↦ ?_, fun x z h ↦ ?_⟩
  · ext a
    exact (Category.assoc a W.hom j).symm
  · obtain ⟨h₁, h₂⟩ := h
    change a ≫ W.hom = b ≫ W.hom at h₂
    let Y : Over U := Over.mk (a ≫ W.hom)
    let aY : Y ⟶ W := Over.homMk a
    let bY : Y ⟶ W := Over.homMk b h₂.symm
    suffices aY = bY by exact congrArg (fun φ ↦ φ.left) this
    refine e.homEquiv.injective ?_
    rw [e.homEquiv_eq aY, e.homEquiv_eq bY]
    change F.map _ _ = F.map _ _
    let T₀ := (classifying e).app S a
    have hT₀ : T₀ = (classifying e).app S b := h₁
    let pick (c : (total F).obj S) (hc : c.1 = a ≫ W.hom ≫ j) :
        F.obj (op ((Over.map j).obj Y)) :=
      F.map (Over.homMk (U := (Over.map j).obj Y) (V := Over.mk c.1) (𝟙 _)
        ((Category.id_comp _).trans (hc.trans (Category.assoc _ _ _).symm))).op c.2
    have hpick : ∀ c c' (hc : c.1 = _) (hc' : c'.1 = _), c = c' → pick c hc = pick c' hc' := by
      rintro c c' _ _ rfl; rfl
    refine Eq.trans ?_ ((hpick T₀ _ rfl ((congrArg Sigma.fst hT₀).symm.trans rfl) hT₀).trans ?_)
    · exact (map_map_eq F _ _ _ (Category.id_comp _) _).symm
    · exact map_map_eq F _ _ _ (Category.id_comp _) _
  · obtain ⟨p, s⟩ := x
    change p = z ≫ j at h
    let Y : Over U := Over.mk z
    let sY : F.obj (op ((Over.map j).obj Y)) :=
      F.map (Over.homMk (U := (Over.map j).obj Y) (V := Over.mk p) (𝟙 _)
        ((Category.id_comp _).trans h)).op s
    let a : Y ⟶ W := e.homEquiv.symm sY
    refine ⟨a.left, sigma_ext F ?_ ?_, Over.w a⟩
    · exact ((reassoc_of% Over.w a) j).trans h.symm
    · refine Eq.trans ?_ ((map_map_eq F (Over.homMk (U := Over.mk (a.left ≫ W.hom ≫ j))
        (V := (Over.map j).obj Y) (𝟙 _) ((Category.id_comp _).trans ((reassoc_of% Over.w a) j).symm))
        ((Over.map j).map a) (Over.homMk a.left rfl) (Category.id_comp _) (e.homEquiv (𝟙 W))))
      have : F.map ((Over.map j).map a).op (e.homEquiv (𝟙 W)) = sY :=
        (e.homEquiv_eq a).symm.trans (e.homEquiv.apply_symm_apply sY)
      rw [this]
      exact (map_map_eq F _ _ _ (Category.comp_id _) s).symm

/-- A sheaf on schemes over `T` that is representable over an open cover of `T` is representable,
with every property of the representing schemes over the cover that is local at the target. -/
theorem exists_representableBy_of_openCover (F : (Over T)ᵒᵖ ⥤ Type u)
    (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F) (𝒰 : T.OpenCover)
    [Small.{u} 𝒰.I₀] (W : ∀ i, Over (𝒰.X i))
    (e : ∀ i, ((Over.map (𝒰.f i)).op ⋙ F).RepresentableBy (W i))
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] (hP : ∀ i, P (W i).hom) :
    ∃ V : Over T, Nonempty (F.RepresentableBy V) ∧ P V.hom := by
  let F' : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨total F, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_total hF)⟩
  let f : ∀ i : Shrink.{u} 𝒰.I₀, yoneda.obj (W ((equivShrink 𝒰.I₀).symm i)).left ⟶ F'.1 :=
    fun i ↦ classifying (e _)
  have hsq (i : Shrink.{u} 𝒰.I₀) := isPullback_classifying (e ((equivShrink 𝒰.I₀).symm i))
  have hf (i : Shrink.{u} 𝒰.I₀) : IsOpenImmersion.presheaf (f i) :=
    haveI := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (@IsOpenImmersion : MorphismProperty Scheme.{u})
    MorphismProperty.of_isPullback (hsq i).flip (MorphismProperty.relative_map (𝒰.map_prop _))
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    refine ⟨fun {S} a ↦ GrothendieckTopology.superset_covering _ ?_
      (Scheme.Cover.mem_grothendieckTopology (Precoverage.ZeroHypercover.pullback₁ a.1 𝒰))⟩
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y g ⟨i⟩
    let i' := equivShrink 𝒰.I₀ i
    have hi : (equivShrink 𝒰.I₀).symm i' = i := Equiv.symm_apply_apply _ _
    have sq := isPullback_classifying (e i)
    obtain ⟨w, hw, -⟩ := ((Types.isPullback_iff _ _ _ _).mp
      (sq.app (op (pullback a.1 (𝒰.f i))))).2.2
      ((total F).map (pullback.fst a.1 (𝒰.f i)).op a) (pullback.snd a.1 (𝒰.f i))
      (pullback.condition (f := a.1) (g := 𝒰.f i))
    let w' : pullback a.1 (𝒰.f i) ⟶ (W ((equivShrink 𝒰.I₀).symm i')).left :=
      w ≫ eqToHom (by rw [hi])
    refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (W ((equivShrink 𝒰.I₀).symm i)).left) i').app
      (op (pullback a.1 (𝒰.f i))) w', ?_⟩
    change (Sigma.ι (fun i ↦ yoneda.obj (W ((equivShrink 𝒰.I₀).symm i)).left) i' ≫
      Sigma.desc f).app (op (pullback a.1 (𝒰.f i))) w' = _
    rw [Sigma.ι_desc]
    refine Eq.trans ?_ hw
    have : ∀ (i₀ : 𝒰.I₀) (h : i = i₀), (classifying (e i₀)).app _
        (w ≫ eqToHom (by rw [h])) = (classifying (e i)).app _ w := by
      rintro _ rfl; simp
    exact this _ hi.symm
  obtain ⟨V, ⟨r⟩⟩ := Scheme.LocalRepresentability.isRepresentable hf
  refine ⟨Over.mk (r.homEquiv (𝟙 V)).1, ⟨representableByOfTotal r⟩,
    IsZariskiLocalAtTarget.of_openCover 𝒰 fun i ↦ ?_⟩
  let ψ : yoneda.obj V ≅ total F := Functor.representableByEquiv r
  let φ : (W i).left ⟶ V := yoneda.preimage (classifying (e i) ≫ ψ.inv)
  have hψ : ψ.hom ≫ totalProj F = yoneda.map (r.homEquiv (𝟙 V)).1 := by
    ext S g
    exact congrArg Sigma.fst (r.homEquiv_eq g)
  have sq : IsPullback φ (W i).hom (r.homEquiv (𝟙 V)).1 (𝒰.f i) := by
    refine IsPullback.of_map yoneda ?_ ?_
    · refine yoneda.map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, ← hψ, Functor.map_preimage, Category.assoc,
        Iso.inv_hom_id_assoc]
      exact (isPullback_classifying (e i)).w
    · rw [Functor.map_preimage, ← hψ]
      refine IsPullback.of_iso (isPullback_classifying (e i)) (Iso.refl _) ψ.symm (Iso.refl _)
        (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp
  change P (pullback.snd (r.homEquiv (𝟙 V)).1 (𝒰.f i))
  rw [← sq.isoPullback_inv_snd]
  exact (P.cancel_left_of_respectsIso _ _).mpr (hP i)

end AlgebraicGeometry.RepresentableLocal

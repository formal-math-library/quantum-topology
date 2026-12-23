import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.HigherFusion.Condensation.Proofs.RawKar.ObjectBaseChange
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Restricting a family of objects to path components

A map into the powers of a space by the vertices of the first index has a restriction to a union
of path components of that space. Its levels are base changes along Kan fibrations, so the
restriction preserves levelwise weak equivalences and Kan levels.

## Main definitions

* `HigherFusion.Condensation.firstPowerMap f`: powers of a map.
* `HigherFusion.Condensation.restrictPoints u S`: the restriction.

## Main results

* `HigherFusion.Condensation.isPullback_firstPowerMap`, `isPullback_restrictPointsMap`
* `HigherFusion.Condensation.isWeakEquivalence_restrictPointsMap`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace HigherFusion.Condensation

variable {n : ℕ} {Z Z' : SSet.{u}}

/-- The powers of a map by the vertices of the first index. -/
def firstPowerMap (f : Z ⟶ Z') : firstPower n Z ⟶ firstPower n Z' :=
  Functor.whiskerLeft _ (vertexPower.flip.map f)

/-- A union of components is the base change of a union of components along any map. -/
theorem isPullback_componentsSubcomplex (r : Z ⟶ Z') (S : Set (SSet.π₀ Z'))
    (l : (componentsSubcomplex Z (SSet.mapπ₀ r ⁻¹' S) : SSet.{u}) ⟶
      (componentsSubcomplex Z' S : SSet.{u}))
    (hl : l ≫ (componentsSubcomplex Z' S).ι = (componentsSubcomplex Z _).ι ≫ r) :
    IsPullback l (componentsSubcomplex Z (SSet.mapπ₀ r ⁻¹' S)).ι
      (componentsSubcomplex Z' S).ι r := by
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app hl L
  · rintro x x' ⟨-, e⟩
    exact Subtype.ext e
  · intro y z e
    refine ⟨⟨z, fun i => ?_⟩, Subtype.ext ?_, rfl⟩
    · change SSet.π₀.mk (r.app _ (vertex (n := L.unop) z i)) ∈ S
      rw [vertex, NatTrans.naturality_apply r]
      exact (congrArg (fun w => SSet.π₀.mk (vertex (n := L.unop) w i) ∈ S) e).mp (y.2 i)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl L) _).trans e.symm

/-- The map of unions of components induced by a map. -/
def componentsMap (r : Z ⟶ Z') (S : Set (SSet.π₀ Z')) :
    (componentsSubcomplex Z (SSet.mapπ₀ r ⁻¹' S) : SSet.{u}) ⟶
      (componentsSubcomplex Z' S : SSet.{u}) where
  app L := ↾fun z => ⟨r.app L z.1, fun i => by
    have h := z.2 i
    change SSet.π₀.mk (r.app _ (vertex (n := L.unop) z.1 i)) ∈ S at h
    rw [vertex, NatTrans.naturality_apply r] at h
    exact h⟩
  naturality L L' θ := by
    ext z
    refine Subtype.ext ?_
    have h := NatTrans.naturality_apply r θ z.1
    exact h

/-- Powers by the vertices of the first index preserve pullbacks. -/
theorem isPullback_firstPowerMap {A B C D : SSet.{u}} {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ D}
    {g : C ⟶ D} (h : IsPullback a b f g) :
    IsPullback (firstPowerMap (n := n) a) (firstPowerMap b) (firstPowerMap f)
      (firstPowerMap g) := by
  refine IsPullback.of_forall_isPullback_app fun K =>
    IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x
    funext v
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h.w L) (x v)
  · rintro x x' ⟨e₁, e₂⟩
    funext v
    exact ((Types.isPullback_iff _ _ _ _).1 (h.app L)).2.1 (x v) (x' v)
      (And.intro (congrFun e₁ v) (congrFun e₂ v))
  · intro y z e
    choose x hx hx' using fun v =>
      ((Types.isPullback_iff _ _ _ _).1 (h.app L)).2.2 (y v) (z v) (congrFun e v)
    exact ⟨x, funext hx, funext hx'⟩

/-- A union of components is included by a Kan fibration. -/
theorem fibration_componentsSubcomplex_ι (S : Set (SSet.π₀ Z)) :
    Fibration (componentsSubcomplex Z S).ι := by
  rw [fibration_iff]
  intro X Y j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨i⟩⟩ := hj
  constructor
  intro f g sq
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨l, hl⟩ := (isComponentwiseMono_componentsSubcomplex S).exists_lift g fun w => by
    have h₁ : SSet.π₀.mk (g.app (op ⦋0⦌) w) =
        SSet.π₀.mk (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm
          ((SimplexCategory.δ j).toOrderHom 0))) := by
      rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
      exact congrArg _ (Subsingleton.elim _ _)
    refine ⟨⟨_, mem_componentsSubcomplex_zero.2 (h₁ ▸ ?_)⟩, rfl⟩
    have e : SSet.stdSimplex.δ j ≫ g =
        (SSet.horn.ι i j hj ≫ f) ≫ (componentsSubcomplex _ S).ι := by
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι]
    have e' := congrArg (fun ψ => ψ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) e
    have hj' : (SSet.stdSimplex.δ j).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        SSet.stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ j).toOrderHom 0) :=
      SSet.stdSimplex.objEquiv.injective (by ext q; fin_cases q; rfl)
    rw [← hj']
    exact e' ▸ mem_componentsSubcomplex_zero.1 ((SSet.horn.ι i j hj ≫ f).app (op ⦋0⦌) _).2
  exact ⟨⟨{ l := l
            fac_left := by rw [← cancel_mono (componentsSubcomplex _ S).ι, Category.assoc, hl, sq.w]
            fac_right := hl }⟩⟩

/-- A power of a Kan fibration is a Kan fibration. -/
theorem fibration_vertexPower_map (a : SimplexCategoryᵒᵖ) (f : Z ⟶ Z') [Fibration f] :
    Fibration ((vertexPower.obj a).map f) := by
  rw [fibration_iff]
  intro X Y i hi
  have := fun v : Fin (a.unop.len + 1) => (inferInstance : Fibration f)
  rw [fibration_iff] at this
  constructor
  intro s t sq
  have sqv : ∀ v, CommSq (s ≫ vertexPower.π a Z v) i f (t ≫ vertexPower.π a Z' v) := fun v =>
    ⟨by rw [Category.assoc, ← vertexPower.map_π, reassoc_of% sq.w]⟩
  have := fun v => (this v i hi).sq_hasLift (sqv v)
  exact ⟨⟨{ l := vertexPower.lift a fun v => (sqv v).lift
            fac_left := vertexPower.hom_ext fun v => by
              rw [Category.assoc, vertexPower.lift_π, CommSq.fac_left]
            fac_right := vertexPower.hom_ext fun v => by
              rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.lift_π,
                CommSq.fac_right] }⟩⟩

instance (S : Set (SSet.π₀ Z)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Fibration ((firstPowerMap (n := n) (componentsSubcomplex Z S).ι).app K) :=
  have := fibration_componentsSubcomplex_ι S
  fibration_vertexPower_map _ _

/-- The part of `X` whose points at the vertices lie in `S`. -/
noncomputable def restrictPoints {X : NUpleSimplicialSpace.{u} (n + 1)} (u : X ⟶ firstPower n Z)
    (S : Set (SSet.π₀ Z)) : NUpleSimplicialSpace.{u} (n + 1) :=
  pullback u (firstPowerMap (componentsSubcomplex Z S).ι)

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)} (u : X ⟶ firstPower n Z) (v : Y ⟶ firstPower n Z)
  (S : Set (SSet.π₀ Z))

/-- The inclusion of the restriction. -/
noncomputable def restrictPointsι : restrictPoints u S ⟶ X :=
  pullback.fst _ _

/-- The inclusion of the restriction is a monomorphism. -/
instance mono_restrictPointsι : Mono (restrictPointsι u S) := by
  have : Mono (firstPowerMap (n := n) (componentsSubcomplex Z S).ι) := by
    have : ∀ K, Mono ((firstPowerMap (n := n) (componentsSubcomplex Z S).ι).app K) := fun K => by
      rw [NatTrans.mono_iff_mono_app]
      exact fun L => (mono_iff_injective _).2 fun a b h =>
        funext fun v => Subtype.ext (congrFun h v)
    exact NatTrans.mono_of_mono_app _
  exact pullback.fst_of_mono

/-- The inclusion of the restriction is a levelwise Kan fibration. -/
instance fibration_restrictPointsι (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Fibration ((restrictPointsι u S).app K) :=
  fibration_of_isPullback ((IsPullback.of_hasPullback u _).app K).flip

/-- The restriction of Kan levels has Kan levels. -/
theorem kanComplex_restrictPoints (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    [SSet.KanComplex (X.obj K)] : SSet.KanComplex ((restrictPoints u S).obj K) :=
  isFibrant_of_fibration ((restrictPointsι u S).app K)

variable {u v}

/-- The map of restrictions induced by a map over the powers. -/
noncomputable def restrictPointsMap (φ : X ⟶ Y) (h : φ ≫ v = u) :
    restrictPoints u S ⟶ restrictPoints v S :=
  pullback.map _ _ _ _ φ (𝟙 _) (𝟙 _) (by rw [h, Category.comp_id]) (by simp)

/-- The induced map lies over the given one. -/
theorem restrictPointsMap_ι (φ : X ⟶ Y) (h : φ ≫ v = u) :
    restrictPointsMap S φ h ≫ restrictPointsι v S = restrictPointsι u S ≫ φ :=
  pullback.lift_fst _ _ _

/-- The restriction of the source of a map over the powers is its base change along the map. -/
theorem isPullback_restrictPointsMap (φ : X ⟶ Y) (h : φ ≫ v = u) :
    IsPullback (restrictPointsMap S φ h) (restrictPointsι u S) (restrictPointsι v S) φ :=
  IsPullback.of_right (by
    have e : restrictPointsMap S φ h ≫ pullback.snd v (firstPowerMap (componentsSubcomplex Z S).ι) =
        pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [e, h]
    exact (IsPullback.of_hasPullback u _).flip) (restrictPointsMap_ι S φ h)
    (IsPullback.of_hasPullback v _).flip

/-- Restriction preserves levelwise weak equivalences. -/
theorem isWeakEquivalence_restrictPointsMap (φ : X ⟶ Y) (h : φ ≫ v = u)
    {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} [SSet.KanComplex (X.obj K)]
    [SSet.KanComplex (Y.obj K)] (hφ : IsWeakEquivalence (φ.app K)) :
    IsWeakEquivalence ((restrictPointsMap S φ h).app K) := by
  obtain ⟨c, h₁, h₂⟩ := hφ.exists_homotopyInverse
  have sq := isPullback_restrictPointsMap S φ h
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse (f := φ.app K) c h₁ h₂ (sq.app K)

end HigherFusion.Condensation

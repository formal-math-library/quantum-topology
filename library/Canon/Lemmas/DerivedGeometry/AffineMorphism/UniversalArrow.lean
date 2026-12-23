import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.SmoothPoints.MapPoint
import Canon.Lemmas.InfinityCat.CoCartesianSliceInitial
import Canon.Lemmas.FurtherNotions.MathlibLinks.CommaCategoryNerve

/-!
# Affine morphisms from universal arrows of categories

Let the points of `Y` lie over the nerve of a category `D`, and let `f : X ⟶ Y` be the base change
of a functor `G : Z ⥤ D`.  A universal arrow from the object of a point `y` to `G` gives an initial
vertex of the fibre product of `f` with `y`, once it lifts to a coCartesian edge from `y`.

If `Y` is the base change along `π₀` of a functor `P : D ⥤ CommAlgCat k`, each arrow of `D` over an
étale map lifts to such an edge, over an étale map of animated algebras.  So the base changes of `f`
to affines are affine and étale when there are universal arrows over étale maps.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_of_universalArrow`: the initial vertex.
* `DerivedGeometry.exists_edge_of_etale`: étale maps lift.
* `DerivedGeometry.isAffineMorphismWith_isEtale_of_universalArrow`: affine étale base changes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat FurtherNotions

noncomputable section

namespace DerivedGeometry

/-- The category with one morphism, in the universes of the categories over algebras. -/
abbrev PointCategory : Type (u + 1) :=
  ULiftHom.{u} (ULift.{u + 1} (Discrete PUnit.{1}))

instance : Subsingleton PointCategory.{u} :=
  inferInstanceAs (Subsingleton (ULift (Discrete PUnit.{1})))

instance (a b : PointCategory.{u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (ULift (ULift.down (ULiftHom.objDown a) ⟶ _)))

variable {D Z : Type (u + 1)} [Category.{u} D] [Category.{u} Z]

/-- **A universal arrow gives an initial vertex**: if `f` is the base change of the functor `G` and
the universal arrow `m` from the object of `y` to `G` lifts to a coCartesian edge from `y`, then the
fibre product of `f` with `y` has an initial vertex, and it carries this edge. -/
theorem exists_isStronglyInitial_of_universalArrow (G : Z ⥤ D) {X Y : SSet.{u + 1}}
    [Quasicategory Y] {p : Y ⟶ nerve D} {r : X ⟶ nerve Z} {f : X ⟶ Y}
    (sq : IsPullback r f (nerveMap G) p) {y y' : Y _⦋0⦌} (e : SSet.Edge y y')
    (he : IsCoCartesianEdge p e.edge) {d : D} {z : Z} (m : d ⟶ G.obj z)
    (hm : p.app _ e.edge = ComposableArrows.mk₁ m)
    (hu : ∀ {z' : Z} (m' : d ⟶ G.obj z'), ∃! h : z ⟶ z', m ≫ G.map h = m') :
    ∃ c : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧ pointFibreProduct.edge c = e.edge := by
  let K : PointCategory.{u} ⥤ D := (Functor.const _).obj d
  let o : (nerve PointCategory.{u} : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm (ULiftHom.objUp ⟨⟨⟨⟩⟩⟩)
  let S := altSlice (SSet.const y : Δ[0] ⟶ Y)
  let π : S ⟶ Y := altSlice.forget _
  have hπ : ι₁ ≫ altSlice.pointCylinder y = π := by
    ext n s
    exact congrArg (fun f : _ ⟶ Y => f.app n
      (stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop))) s.2.2
  have hy : p.app _ y = nerveEquiv.symm d := by
    rw [← e.src_eq, δ_naturality_apply, hm]
    exact ComposableArrows.ext₀ rfl
  have hK : (SSet.const y : S ⟶ Y) ≫ p = SSet.const o ≫ nerveMap K := by
    rw [const_comp, const_comp, hy]
    rfl
  -- The slice of `Y` and the fibre product lie over comma categories.
  obtain ⟨LS, -, hS₂, hS₃⟩ := exists_comma_nerveLift.{u, u + 1} (F := K) (G := 𝟭 D)
    (SSet.const o) (π ≫ p) (altSlice.pointCylinder y ≫ p)
    (by rw [← Category.assoc, altSlice.ι₀_pointCylinder, hK])
    (by rw [← Category.assoc, hπ]; rfl)
  let P := pointFibreProduct f y
  let a : (P : SSet.{u + 1}) ⟶ X := P.ι ≫ fst _ _
  let b : (P : SSet.{u + 1}) ⟶ S := P.ι ≫ snd _ _
  have sqP : IsPullback a b f π := isPullback_fibreProduct f π
  obtain ⟨LP, -, hP₂, hP₃⟩ := exists_comma_nerveLift.{u, u + 1} (F := K) (G := G)
    (SSet.const o) (a ≫ r) ((b ▷ Δ[1]) ≫ altSlice.pointCylinder y ≫ p)
    (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, altSlice.ι₀_pointCylinder, hK, ← Category.assoc,
      comp_const])
    (by rw [ι₁_comp_assoc, ← Category.assoc ι₁, hπ, Category.assoc a, sq.w, ← Category.assoc,
      ← sqP.w, Category.assoc])
  let Φ : Comma K G ⥤ Comma K (𝟭 D) := Comma.preRight K G (𝟭 D)
  have hLP : LP ≫ nerveMap Φ = b ≫ LS := by
    refine comma_hom_ext.{u, u + 1} (hom_ext_of_app_one fun _ => ComposableArrows.ext₁
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) ?_ ?_
    · have h : (LP ≫ nerveMap (Comma.snd K G)) ≫ nerveMap G = b ≫ π ≫ p := by
        rw [hP₂, Category.assoc a, sq.w, ← Category.assoc, sqP.w, Category.assoc]
      rw [Category.assoc b, hS₂, ← h]
      rfl
    · rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hS₃, ← hP₃,
        whiskerRight_nerveMap_comp_nerveHomotopy]
      rfl
  -- The vertex of the fibre product over the universal arrow.
  let z₀ : (nerve Z : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm z
  have hy' : p.app _ y' = (nerveMap G).app _ z₀ := by
    rw [← e.tgt_eq, δ_naturality_apply, hm]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨x, hx₁, hx₂⟩ := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 z₀ y' hy'.symm
  let s : S _⦋0⦌ := slicePointOfEdge e
  have hs : π.app _ s = y' := SSet.yonedaEquiv_const _
  let c : (P : SSet.{u + 1}) _⦋0⦌ := ⟨(x, s), hx₂.trans hs.symm⟩
  have hce : pointFibreProduct.edge c = e.edge := by
    change SSet.yonedaEquiv (lift _ (𝟙 Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) = _
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hse : (homotopyEdge (altSlice.pointCylinder y) s).edge = e.edge := by
    refine Eq.trans (congrArg (s.1.1.app _) (Prod.ext (Prod.ext ?_ ?_) rfl)) hce
    · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  let c₀ : Comma K G := ⟨ULiftHom.objUp ⟨⟨⟨⟩⟩⟩, z, m⟩
  have hc₀ : IsInitial c₀ := IsInitial.ofUniqueHom
    (fun c' => ⟨𝟙 _, (hu c'.hom).choose, by
      exact (Category.id_comp _).trans (hu c'.hom).choose_spec.1.symm⟩)
    fun c' f => CommaMorphism.ext (Subsingleton.elim _ _)
      ((hu c'.hom).unique (f.w.symm.trans (Category.id_comp _)) (hu c'.hom).choose_spec.1)
  have hc : LP.app _ c = nerveEquiv.symm c₀ := by
    refine (Equiv.symm_apply_apply nerveEquiv (LP.app _ c)).symm.trans (congrArg nerveEquiv.symm ?_)
    refine comma_obj_ext.{u, u + 1} (Subsingleton.elim _ _) ?_ ?_
    · have := congrArg (fun φ => φ.app (op ⦋0⦌) c) hP₂
      exact congrArg nerveEquiv (this.trans hx₁)
    · let i : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
      have h₁ := (component_eq_app_σ (InfinityCat.nerveHomotopy (Comma.natTrans K G)) _).symm.trans
        (component_nerveHomotopy (Comma.natTrans K G) (nerveEquiv (LP.app _ c)))
      have h₂ := congrArg (fun φ => φ.app (op ⦋1⦌) (((P : SSet.{u + 1}).σ 0 c, i) :
        ((P : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌)) hP₃
      have h₃ := (σ_naturality_apply LP 0 c).trans (congrArg ((nerve (Comma K G)).σ 0)
        (Equiv.symm_apply_apply nerveEquiv (LP.app _ c)).symm)
      refine h₁.symm.trans ((congrArg (fun v => (InfinityCat.nerveHomotopy
        (Comma.natTrans K G)).app (op ⦋1⦌) (v, i)) h₃.symm).trans (h₂.trans ?_))
      exact (congrArg (p.app _) hse).trans hm
  have hini : IsInitialOver LS s :=
    have : (Comma.snd K (𝟭 D)).Faithful :=
      ⟨fun h => CommaMorphism.ext (Subsingleton.elim _ _) h⟩
    altSlice.isInitialOver_of_isCoCartesianEdge (X := d) LS (Comma.snd K (𝟭 D))
      (Comma.natTrans K (𝟭 D)) hS₃ (by rw [hse]; exact he)
  refine ⟨c, fun n σ hσ => ?_, hce⟩
  obtain ⟨τ, hτ⟩ := nerve_boundary_extension_of_isInitial hc₀ n (σ ≫ LP)
    ((congrArg (LP.app _) hσ).trans hc)
  obtain ⟨l, hl, hl'⟩ := hini n (σ ≫ b) (τ ≫ nerveMap Φ)
    (by rw [Category.assoc, ← hLP, ← Category.assoc, ← hτ, Category.assoc])
    (congrArg (b.app _) hσ)
  let t : Δ[n + 1] ⟶ X := sq.lift (τ ≫ nerveMap (Comma.snd K G)) (l ≫ π) (by
    rw [Category.assoc l, ← hS₂, ← Category.assoc l, hl']
    rfl)
  refine ⟨sqP.lift t l (sq.lift_snd _ _ _), sqP.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sqP.lift_fst]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, ← Category.assoc, hτ, Category.assoc σ, hP₂,
        Category.assoc σ]
    · rw [Category.assoc, sq.lift_snd, ← Category.assoc, hl, Category.assoc σ, Category.assoc σ,
        sqP.w]
  · rw [Category.assoc, sqP.lift_snd, hl]

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (P : D ⥤ CommAlgCat.{u} k) {Y : SSet.{u + 1}} {p : Y ⟶ nerve D} {q : Y ⟶ animatedAlgebras k}
  (sq : IsPullback p q (nerveMap P) (animatedAlgebras.piZero k))

include hT sq

/-- **Arrows over étale maps lift**: for a prestack pulled back along `π₀`, an étale map `φ` out of
the components of a point `y` is, up to an isomorphism of its target, such that every arrow over it
out of the object of `y` lifts to a coCartesian edge over an étale map of animated algebras. -/
theorem exists_edge_of_etale (y : Y _⦋0⦌) {R : CommAlgCat.{u} k}
    (φ : P.obj (nerveEquiv (p.app _ y)) ⟶ R) (hφ : φ.hom.toRingHom.Etale) :
    ∃ (S : CommAlgCat.{u} k) (i : R ≅ S), ∀ {b : D} (m : nerveEquiv (p.app _ y) ⟶ b),
      ComposableArrows.mk₁ (P.map m) = ComposableArrows.mk₁ (φ ≫ i.hom) →
        ∃ (y' : Y _⦋0⦌) (e : SSet.Edge y y'), IsCoCartesianEdge p e.edge ∧
          p.app _ e.edge = ComposableArrows.mk₁ m ∧ animatedAlgebras.IsEtale (q.app _ e.edge) := by
  have h : nerveEquiv ((animatedAlgebras.piZero k).app _ (q.app _ y)) =
      P.obj (nerveEquiv (p.app _ y)) :=
    congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) y)) sq.w.symm
  obtain ⟨B, e, i, he, hec, hi⟩ := animatedAlgebras.exists_etale_edge hT (q.app _ y)
    (eqToHom h ≫ φ) (by
      generalize nerveEquiv ((animatedAlgebras.piZero k).app _ (q.app _ y)) = A at h
      subst h
      rwa [eqToHom_refl, Category.id_comp])
  refine ⟨_, i.symm, fun {b} m hm => ?_⟩
  have hφ' {A A' C : CommAlgCat.{u} k} (h : A = A') (ψ : A' ⟶ C) :
      ComposableArrows.mk₁ ψ = ComposableArrows.mk₁ (eqToHom h ≫ ψ) := by
    subst h
    rw [eqToHom_refl, Category.id_comp]
  have hme : (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ m : (nerve D) _⦋1⦌) =
      (animatedAlgebras.piZero k).app _ e.edge := by
    refine (nerveMap_app_mk₁ P m).trans (hm.trans ((hφ' h _).trans ?_))
    rw [← Category.assoc, ← hi, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
    exact mk₁_homEquiv_map (animatedAlgebras.piZero k) e
  obtain ⟨ε, hε₁, hε₂⟩ := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋1⦌)))).2.2 _ _ hme
  replace hε₁ : p.app _ ε = ComposableArrows.mk₁ m := hε₁
  replace hε₂ : q.app _ ε = e.edge := hε₂
  have hy : Y.δ 1 ε = y := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.1 _ _ ⟨?_, ?_⟩
  · refine ⟨_, SSet.Edge.mk ε hy rfl, IsCoCartesianEdge.of_isPullback sq.flip ?_, hε₁, ?_⟩
    · exact hε₂.symm ▸ hec
    · exact hε₂.symm ▸ he
  · refine (δ_naturality_apply p 1 ε).trans ((congrArg _ hε₁).trans ?_)
    exact ComposableArrows.ext₀ rfl
  · exact (δ_naturality_apply q 1 ε).trans ((congrArg _ hε₂).trans e.src_eq)

/-- **Universal arrows over étale maps give affine étale base changes**: for a base change `f` of a
functor `G`, over a `Y` pulled back along `π₀`, the base changes to affines are affine and étale, as
`IsAffineMorphismWith` asks of a morphism of prestacks, when every object has a universal arrow to
`G` over an étale map of algebras, whose target may be replaced by an isomorphic algebra. -/
theorem isAffineMorphismWith_isEtale_of_universalArrow (G : Z ⥤ D) {X : SSet.{u + 1}}
    [Quasicategory Y] {r : X ⟶ nerve Z} {f : X ⟶ Y} (sq' : IsPullback r f (nerveMap G) p)
    (hu : ∀ a : D, ∃ (R : CommAlgCat.{u} k) (φ : P.obj a ⟶ R), φ.hom.toRingHom.Etale ∧
      ∀ (S : CommAlgCat.{u} k) (i : R ≅ S), ∃ (z : Z) (m : a ⟶ G.obj z),
        ComposableArrows.mk₁ (P.map m) = ComposableArrows.mk₁ (φ ≫ i.hom) ∧
          ∀ {z' : Z} (m' : a ⟶ G.obj z'), ∃! h : z ⟶ z', m ≫ G.map h = m') :
    ∀ y : Y _⦋0⦌, ∃ c : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧ q.app _ (pointFibreProduct.edge c) ∈ {e | animatedAlgebras.IsEtale e} := by
  intro y
  obtain ⟨R, φ, hφ, h⟩ := hu (nerveEquiv (p.app _ y))
  obtain ⟨S, i, hi⟩ := exists_edge_of_etale hT P sq y φ hφ
  obtain ⟨z, m, hm, hz⟩ := h S i
  obtain ⟨y', e, hec, hem, he⟩ := hi m hm
  obtain ⟨c, hc, hce⟩ := exists_isStronglyInitial_of_universalArrow G sq' e hec m hem hz
  exact ⟨c, hc, hce ▸ he⟩

end DerivedGeometry

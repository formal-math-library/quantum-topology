/-
Final objects under an object of a comma category of a functor preserving contractible colimits.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Creation
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.Bridge.Proofs.InfinityCat.Sifted.FibreProducts
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.IndPreservation.RightExact
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UnderObjectsSlice
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FinalWithInitial
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.UnderRepresentatives

/-!
# Final objects under an object of a comma category

Let `P` be presentable, `D` have small fillers, `G : P ⟶ D` preserve the colimits of small
weakly contractible shapes and `x` be an object of `G / d`.  The objects of `G / d` under `x` have
a final one, although `G / d` itself need not: an object over an initial object of `P` maps to
`x`, and the objects under it form a quasicategory with an initial vertex, colimits of small
diagrams whose shape has an initial vertex and, from the generators of `P`, a small set of
vertices from which all are weakly colimits.  It is a relative form of the adjoint functor
theorem (compare Lurie, *Higher topos theory*, Proposition 5.5.2.2).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_altSlice_of_leftFibration`
* `FieldTheoryResults.DefectTriple.exists_edge_from_initial`
* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_altSlice_overObjects`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

open InfinityCat.underObjects in
/-- A final vertex of `E` gives a final object under every vertex of `E`. -/
theorem exists_isStronglyFinal_underObjects {E : SSet.{u}} {z : E _⦋0⦌}
    (hz : IsStronglyFinal z) (x : E _⦋0⦌) :
    ∃ t : (underObjects (𝟙 E) x) _⦋0⦌, IsStronglyFinal t := by
  obtain ⟨l⟩ := hz.nonempty_edge x
  refine ⟨ofEdge (G := 𝟙 E) l, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hz n (σ ≫ base (𝟙 E) x)
    ((congrArg ((base (𝟙 E) x).app _) hσ).trans (base_ofEdge (G := 𝟙 E) l))
  obtain ⟨F, hF₀, hF₁, hF⟩ := hz.exists_extension_ends (S := ∂Δ[n + 1]) (homotopy σ)
    (SSet.const x) τ (by rw [(homotopy_ends σ).1, comp_const])
    (by rw [(homotopy_ends σ).2, Category.comp_id, hτ]) fun m b hb => by
      have hlast : (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op b =
          (boundaryVertex n (Fin.last (n + 1))).1 := by
        refine SSet.stdSimplex.ext _ _ fun _ => ?_
        have hsurj : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨i, hi⟩ := hsurj (Fin.last (n + 1))
        exact le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i)))
      refine (congrArg (τ.app _) hlast).trans ?_
      refine (congrArg (fun ψ : (∂Δ[n + 1] : SSet.{u}) ⟶ E =>
        ψ.app _ (boundaryVertex n (Fin.last (n + 1)))) hτ).trans ?_
      exact (congrArg ((base (𝟙 E) x).app _) hσ).trans (base_ofEdge (G := 𝟙 E) l)
  refine ⟨mk τ F hF₀ (hF₁.trans (Category.comp_id _).symm), hom_ext ?_ ?_⟩
  · rw [Category.assoc, mk_base, hτ]
  · rw [homotopy_comp, homotopy_mk, hF]

/-- A final vertex in the source of a left fibration gives a final object in the fat slice under
every vertex of the target that is an image. -/
theorem exists_isStronglyFinal_altSlice_of_leftFibration {E W : SSet.{u}} [Quasicategory W]
    {U : E ⟶ W} (hU : leftFibrations U) {z : E _⦋0⦌} (hz : IsStronglyFinal z) (x : E _⦋0⦌) :
    ∃ t : (altSlice (SSet.const (U.app _ x) : (Δ[0] : SSet.{u}) ⟶ W)) _⦋0⦌,
      IsStronglyFinal t := by
  obtain ⟨t, ht⟩ := exists_isStronglyFinal_underObjects hz x
  obtain ⟨Φ, hΦ, -⟩ := underObjects.exists_isIso_pullback_altSlice (𝟙 W) (U.app _ x)
  exact ⟨_, IsStronglyFinal.app_of_isIso (φ := Φ ≫ Limits.pullback.fst _ _)
    (IsStronglyFinal.app_of_trivialFibration
      (underObjects.trivialFibrations_postcomp hU x) ht)⟩

/-- A simplicial set with a strongly initial vertex is weakly contractible. -/
theorem isWeakEquivalence_toPt_of_isStronglyInitial {K : SSet.{u}} {k : K _⦋0⦌}
    (hk : IsStronglyInitial k) : Canon.IsWeakEquivalence (toPt_o K) := by
  obtain ⟨H, h₀, h₁, -⟩ := hk.exists_contraction
  refine Canon.IsWeakEquivalence.of_homotopy_inverse (toPt_o _) (SSet.const k)
    (Homotopy.ofCylinder H (h₀.trans (comp_const _ _).symm) h₁) ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext
    ((SSet.const k : Δ[0] ⟶ K) ≫ toPt_o K) (𝟙 _)]
  exact Homotopy.constant _

variable {P D : SSet.{u}} [Quasicategory P] [Quasicategory D]

omit [Quasicategory P] in
/-- Every object of `G / d` receives an edge from one over an initial object of `P`. -/
theorem exists_edge_from_initial (G : P ⟶ D) (d : D _⦋0⦌) {x₀ : P _⦋0⦌}
    (hx₀ : IsStronglyInitial x₀) (x : (overObjects G d) _⦋0⦌) :
    ∃ (v : (overObjects G d) _⦋0⦌) (x' : (underObjects (𝟙 (overObjects G d)) v) _⦋0⦌),
      (overObjects.base G d).app _ v = x₀ ∧ (underObjects.base _ v).app _ x' = x := by
  let π := overObjects.base G d
  obtain ⟨a⟩ := hx₀.nonempty_edge (π.app _ x)
  let A : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  obtain ⟨L, -, hL₁, hL⟩ := overObjects.liftsHomotopiesFromOne_base G d A (constEdge Δ[0] a)
    (fst _ _ ≫ Subcomplex.isInitialBot.to (overObjects G d)) (SSet.const x)
    (by ext _ ⟨⟨_, hz⟩, _⟩; exact hz.elim)
    (by rw [ι₁_constEdge, const_comp])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim)
  let v := SSet.yonedaEquiv (ι₀ ≫ L)
  have hv : ι₀ ≫ L = SSet.const v :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero v)
  refine ⟨v, SSet.yonedaEquiv (underObjects.mk (G := 𝟙 _) (SSet.const x) L hv
    (hL₁.trans (Category.comp_id _).symm)), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hL, ι₀_constEdge, yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, underObjects.mk_base, yonedaEquiv_const]

/-- Under an object `v` of `G / d` over an initial object of `P`, every object is weakly the
colimit of a diagram over the generators of `P`. -/
theorem exists_diagram_over_generators {G : P ⟶ D} {d : D _⦋0⦌} {x₀ : P _⦋0⦌}
    (hx₀ : IsStronglyInitial x₀) {v : (overObjects G d) _⦋0⦌}
    (hv : (overObjects.base G d).app _ v = x₀) (y : (underObjects (𝟙 (overObjects G d)) v) _⦋0⦌)
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ P}
    (hh : IsColimitCocone h
      ((overObjects.base G d).app _ ((underObjects.base _ v).app _ y)))
    (hGh : IsColimitCocone (h ≫ G)
      (G.app _ ((overObjects.base G d).app _ ((underObjects.base _ v).app _ y))))
    (k : K _⦋0⦌) :
    ∃ q : K ⟶ underObjects (𝟙 (overObjects G d)) v,
      (∀ j : K _⦋0⦌, (overObjects.base G d).app _ ((underObjects.base _ v).app _ (q.app _ j)) =
        (ι₀ ≫ h).app _ j) ∧
      ∀ (u : (underObjects (𝟙 (overObjects G d)) v) _⦋0⦌)
        (c : K ⊗ Δ[1] ⟶ underObjects (𝟙 (overObjects G d)) v),
        ι₀ ≫ c = q → ι₁ ≫ c = SSet.const u → Nonempty (Edge y u) := by
  obtain ⟨w, g, rfl⟩ := underObjects.exists_ofEdge_eq y
  simp only [underObjects.base_ofEdge] at hh hGh
  let π := overObjects.base G d
  let γ : Δ[1] ⟶ overObjects G d := SSet.yonedaEquiv.symm g.edge
  -- the cocone over `x₀` in the direction of the interval
  let S : (K ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : K ⟶ K ⊗ Δ[1])
  obtain ⟨Hp, hHp₀, hHp₁, hHpS⟩ := hx₀.exists_extension_ends (S := S)
    (snd (S : SSet.{u}) Δ[1] ≫ γ ≫ π) (SSet.const x₀) h
    (by rw [reassoc_of% ι₀_snd_edge g (S : SSet.{u}), const_comp, hv, comp_const])
    (by
      rw [reassoc_of% ι₁_snd_edge g (S : SSet.{u}), const_comp]
      ext m ⟨_, j, rfl⟩
      exact (congrArg (fun φ : K ⟶ P => φ.app m j) hh.choose).symm)
    fun n b _ => InitialVertex.const_app_zero x₀ _
  -- lifted from the end `1`
  let sw : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let A : (K ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : K ⟶ K ⊗ Δ[1])
  obtain ⟨L, hLA, hLf, hL⟩ := overObjects.liftsHomotopiesFromOne_base G d A (sw ≫ Hp)
    (SSet.const v) (snd K Δ[1] ≫ γ)
    (by
      rw [const_comp, hv]
      ext m ⟨⟨_, j, rfl⟩, t⟩
      exact (congrArg (fun φ : K ⊗ Δ[1] ⟶ P => φ.app m (j, t)) hHp₀).symm)
    (by
      ext m ⟨j, s⟩
      exact (congrArg (fun φ : (S : SSet.{u}) ⊗ Δ[1] ⟶ P =>
        φ.app m (⟨_, ⟨j, rfl⟩⟩, s)) hHpS).symm)
    (by
      rw [comp_const]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨_, j, rfl⟩
      exact (congrArg (fun φ : K ⟶ overObjects G d => φ.app m j) (ι₀_snd_edge g K)).symm)
  let L' : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ overObjects G d := sw ≫ L
  let hW : K ⊗ Δ[1] ⟶ overObjects G d := ι₁ ≫ L'
  have hL'₀ : ι₀ ≫ L' = SSet.const v := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨j, t⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ overObjects G d =>
      φ.app m (⟨_, ⟨j, rfl⟩⟩, t)) hLA
  have hWπ : hW ≫ π = h := by
    ext m ⟨j, t⟩
    exact (congrArg (fun φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ P =>
      φ.app m ((j, endSimplex m 1), t)) hL).trans
        (congrArg (fun φ : K ⊗ Δ[1] ⟶ P => φ.app m (j, t)) hHp₁)
  have hW₁ : ι₁ ≫ hW = SSet.const w := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun j => ?_
    exact (congrArg (fun φ : K ⊗ Δ[1] ⟶ overObjects G d => φ.app m (j, endSimplex m 1)) hLf).trans
      (congrArg (fun φ : K ⟶ overObjects G d => φ.app m j) (ι₁_snd_edge g K))
  let hE : K ⊗ Δ[1] ⟶ underObjects (𝟙 (overObjects G d)) v :=
    underObjects.mk hW L' hL'₀ (Category.comp_id _).symm
  have hE₁ : ι₁ ≫ hE = SSet.const (underObjects.ofEdge g) := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, hW₁, const_comp, underObjects.base_ofEdge]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk,
        underObjects.homotopy_const_ofEdge]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨j, s⟩
      exact congrArg (fun φ : K ⊗ Δ[1] ⟶ overObjects G d => φ.app m (j, s)) hLf
  have hWcolim : IsColimitCocone hW w := by
    refine IsColimitCocone.of_isPullback (IsPullback.of_hasPullback G
      (altSliceOver.forget (SSet.yonedaEquiv.symm d))) hW₁ ?_ ?_
    · rw [show hW ≫ Limits.pullback.fst _ _ = h from hWπ]
      exact hh
    · rw [show hW ≫ Limits.pullback.fst _ _ = h from hWπ]
      exact hGh
  refine ⟨ι₀ ≫ hE, fun j => ?_, fun u c hc₀ hc₁ => ?_⟩
  · refine Eq.trans ?_ (congrArg (fun φ : K ⊗ Δ[1] ⟶ P => (ι₀ ≫ φ).app _ j) hWπ)
    exact congrArg (fun φ : K ⊗ Δ[1] ⟶ overObjects G d => π.app _ ((ι₀ ≫ φ).app _ j))
      (underObjects.mk_base (G := 𝟙 (overObjects G d)) hW L' hL'₀ (Category.comp_id _).symm)
  · let U := underObjects.base (𝟙 (overObjects G d)) v
    have hc₁' : ι₁ ≫ c ≫ U = SSet.const (U.app _ u) := by
      rw [← Category.assoc, hc₁, const_comp]
    have hc₀' : ι₀ ≫ c ≫ U = ι₀ ≫ hW := by
      rw [← Category.assoc, hc₀, Category.assoc, underObjects.mk_base]
    obtain ⟨b, hb⟩ := hWcolim.exists_cls_comp_constCls_eq rfl hW₁
      (MapEdge.cls (c ≫ U) hc₀' hc₁')
    obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hb
    obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := (rfl : ι₀ ≫ hW = ι₀ ≫ hW))
      (a₁ := hW₁) (b₀ := ι₀_constEdge b) (b₁ := ι₁_constEdge b) (c₀ := hc₀') (c₁ := hc₁')
      h₂ h₀ h₁ k
    let f := MapEdge.component hE rfl hE₁ k
    let e := MapEdge.component c hc₀ hc₁ k
    obtain ⟨τ, hτ₂, hτ₁, -⟩ := (underObjects.leftFibrations_base _ v).exists_triangle f.edge e.edge
      s.simplex (f.src_eq.trans e.src_eq.symm) (s.d₂.trans (by
        change SSet.yonedaEquiv _ = U.app _ (SSet.yonedaEquiv _)
        rw [← SSet.yonedaEquiv_comp, Category.assoc, underObjects.mk_base]))
      (s.d₁.trans (by
        change SSet.yonedaEquiv _ = U.app _ (SSet.yonedaEquiv _)
        rw [← SSet.yonedaEquiv_comp, Category.assoc]))
    exact ⟨Edge.mk ((underObjects (𝟙 (overObjects G d)) v).δ 0 τ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
        ((congrArg ((underObjects (𝟙 (overObjects G d)) v).δ 0) hτ₂).trans
          (f.tgt_eq.trans (SSet.const_app_vertex _ _))))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
        ((congrArg ((underObjects (𝟙 (overObjects G d)) v).δ 0) hτ₁).trans
          (e.tgt_eq.trans (SSet.const_app_vertex _ _))))⟩

/-- The objects of `G / d` under one over a given vertex that lie over a small set of vertices of
`P` have a small set of representatives up to invertible edges. -/
theorem exists_small_representatives_under (hP : HasSmallFillers.{w} P)
    (hD : HasSmallFillers.{w} D) (G : P ⟶ D) (d : D _⦋0⦌) (v : (overObjects G d) _⦋0⦌)
    (T : Set (P _⦋0⦌)) [Small.{w} T] :
    ∃ S : Set ((underObjects (𝟙 (overObjects G d)) v) _⦋0⦌), Small.{w} S ∧
      ∀ y, (overObjects.base G d).app _ ((underObjects.base _ v).app _ y) ∈ T →
        ∃ r ∈ S, ∃ e : Edge y r, Nonempty e.InvStruct := by
  obtain ⟨S₁, hS₁, -, hcov₁⟩ := exists_small_representatives (F := G) hD T d
  obtain ⟨S₂, hS₂, hcov₂⟩ := exists_small_underObjects_representatives_invertible
    (hP.overObjects hD G d)
    (𝟙 (overObjects G d)) v S₁
  refine ⟨S₂, hS₂, fun y hy => ?_⟩
  let U := underObjects.base (𝟙 (overObjects G d)) v
  have hU : leftFibrations U := underObjects.leftFibrations_base _ v
  have := underObjects.quasicategory (𝟙 (overObjects G d)) v
  obtain ⟨r₁, ε, hr₁, ⟨I⟩⟩ := hcov₁ _ hy
  obtain ⟨e, he, he'⟩ := hU.exists_lift_edge y ε.edge ε.src_eq
  let e₁ : Edge y ((underObjects (𝟙 (overObjects G d)) v).δ 0 e) := Edge.mk e he rfl
  have he₁ := (isInvertibleEdge_iff_isIso_homMk e₁).1
    (hU.isInvertibleEdge_of_map ⟨I.ofEq he'.symm⟩)
  obtain ⟨r, hr, e₂, he₂⟩ := hcov₂ ((underObjects (𝟙 (overObjects G d)) v).δ 0 e)
    (Set.mem_of_eq_of_mem (by rw [δ_naturality_apply, he', ε.tgt_eq]) hr₁)
  obtain ⟨J⟩ := he₂
  have he₂' := (isInvertibleEdge_iff_isIso_homMk e₂).1 ⟨J.ofEq rfl⟩
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
      Truncated.HomotopyCategory.homMk e₂.toTruncated)
  exact ⟨r, hr, c, nonempty_invStruct_of_isIso_homMk c (by rw [hc]; infer_instance)⟩

/-- **Objects under an object of `G / d` have a final one**, when `P` is presentable, `D` has
small fillers and `G` preserves the colimits of small weakly contractible shapes. -/
theorem exists_isStronglyFinal_altSlice_overObjects (hP : InfinityCat.IsPresentable.{w} P)
    (hD : HasSmallFillers.{w} D) (G : P ⟶ D)
    (hG : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → Canon.IsWeakEquivalence (toPt_o K) →
      PreservesColimitsOfShape K G)
    (d : D _⦋0⦌) (x : (overObjects G d) _⦋0⦌) :
    ∃ z : (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶ overObjects G d)) _⦋0⦌,
      IsStronglyFinal z := by
  have hfP := hasSmallFillers_of_locallySmall hP.2.1
  have hbot : ∀ n, Small.{w} (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := fun n =>
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun z => z.2.elim⟩
    inferInstance
  have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun z => z.2.elim⟩
  obtain ⟨h₀, x₀, -, hh₀⟩ := hP.hasColimitsOfShape hbot (Subcomplex.isInitialBot.to P)
  have hx₀ := (isColimitCocone_iff_isStronglyInitial_of_isEmpty h₀ x₀).1 hh₀
  obtain ⟨v, x', hv, rfl⟩ := exists_edge_from_initial G d hx₀ x
  let U := underObjects.base (𝟙 (overObjects G d)) v
  have hU : leftFibrations U := underObjects.leftFibrations_base _ v
  have := underObjects.quasicategory (𝟙 (overObjects G d)) v
  have hfW := hfP.overObjects hD G d
  obtain ⟨i, hi, -⟩ := underObjects.isStronglyInitial_id v
  obtain ⟨κ, T, hκ, hT, -, hgen⟩ := hP.2.2
  obtain ⟨S, hS, hcov⟩ := exists_small_representatives_under hfP hD G d v T
  obtain ⟨z, hz⟩ := exists_isStronglyFinal_of_isStronglyInitial
    (hasSmallFillers_underObjects hfW hfW (𝟙 (overObjects G d)) v) hi
    (fun K hK k hk => hasColimitsOfShape_of_leftFibration hU.isCoCartesianFibration
      (fun e => hU.isCoCartesianEdge e) hk
      (hasColimitsOfShape_of_isPullback (a := overObjects.base G d)
        (b := Limits.pullback.snd _ _) (IsPullback.of_hasPullback _ _) (hP.hasColimitsOfShape hK)
        (hG K hK (isWeakEquivalence_toPt_of_isStronglyInitial hk))))
    S fun y => by
      obtain ⟨K, hK, p, c, hfil, hpT, hc, hcy⟩ :=
        hgen ((overObjects.base G d).app _ (U.app _ y))
      have hcol := isColimitCocone_of_sset hc
      rw [hcy] at hcol
      obtain ⟨k⟩ := SSet.IsCardinalFiltered.nonempty_vertex hκ.aleph0_le hfil
      obtain ⟨q, hq, hedge⟩ := exists_diagram_over_generators hx₀ hv y hcol
        (hG K hK (isSifted_of_isCardinalFiltered hκ hfil).isWeakEquivalence_toPt _ _ hcol) k
      refine ⟨K, q, fun j => hcov _ (Set.mem_of_eq_of_mem ?_ (hpT j)), hedge⟩
      rw [hq j, ι₀_coconeCylinder]
  exact exists_isStronglyFinal_altSlice_of_leftFibration hU hz x'

end FieldTheoryResults.DefectTriple

end

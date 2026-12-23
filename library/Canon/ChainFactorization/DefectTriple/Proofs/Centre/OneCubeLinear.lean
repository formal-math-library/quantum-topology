/-
Pairs in powers along the slice over a cube: presentability and linearity of the tensor product.
-/
import Canon.Bridge.Proofs.InfinityCat.BilinearDomain.Ends
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.PowerValues
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SlicePowersSmall
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SlotColimits
import Canon.Lemmas.ChainFactorization.Powers.Currying
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FurtherNotions.ModuleUnit.Underlying
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# Pairs in powers along the slice over a cube

In a marked power of a presentably symmetric monoidal category along variables with an initial
object over one point, an object sending all edges to coCartesian ones is its value at the initial
object, so pairs of one with a fixed second member form a presentable category.  Their tensor
product has at each variable the values of a tuple in which at most one member moves, so it keeps
small weakly contractible colimits (Lurie, *Higher algebra*, 3.2.3.1).

## Main results

* `FieldTheoryResults.DefectTriple.preservesColimitsOfShape_tensor_markedPowers`
* `FieldTheoryResults.DefectTriple.exists_linear_actionPairs`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Every map of pointed sets has a transport. -/
private theorem exists_transport (hq : IsCoCartesianFibration q) {i j : ℕ}
    (φ : FinPtd.of.{u} i ⟶ FinPtd.of j) :
    ∃ T : (fibre q (NFin.pt i) : SSet.{u}) ⟶ fibre q (NFin.pt j),
      IsAssociatedFunctor q (nerve.edgeMk φ) T :=
  IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _

/-- Transports compose along maps of pointed sets. -/
private theorem transport_comp (hq : IsCoCartesianFibration q) {i j k : ℕ}
    {φ : FinPtd.of.{u} i ⟶ FinPtd.of j} {ψ : FinPtd.of.{u} j ⟶ FinPtd.of k}
    {χ : FinPtd.of.{u} i ⟶ FinPtd.of k} (h : φ ≫ ψ = χ)
    {F : (fibre q (NFin.pt i) : SSet.{u}) ⟶ fibre q (NFin.pt j)}
    {G : (fibre q (NFin.pt j) : SSet.{u}) ⟶ fibre q (NFin.pt k)}
    {H : (fibre q (NFin.pt i) : SSet.{u}) ⟶ fibre q (NFin.pt k)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk φ) F) (hG : IsAssociatedFunctor q (nerve.edgeMk ψ) G)
    (hH : IsAssociatedFunctor q (nerve.edgeMk χ) H) : AreNaturallyEquivalent (F ≫ G) H :=
  IsAssociatedFunctor.areNaturallyEquivalent_comp hq h hF hG hH

/-- A transport along a map that forgets all points is constant. -/
theorem exists_areNaturallyEquivalent_const_of_eq_none (hq : IsSymmetricMonoidal q) {n : ℕ}
    {χ : FinPtd.of.{u} n ⟶ FinPtd.of 1} (hχ : ∀ i, χ i = none)
    {H : (fibre q (NFin.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt 1)}
    (hH : IsAssociatedFunctor q (nerve.edgeMk χ) H) {A : SSet.{u}}
    (a : A ⟶ (fibre q (NFin.pt n) : SSet.{u})) :
    ∃ y, AreNaturallyEquivalent (a ≫ H) (SSet.const y) := by
  have hc := hq.isCoCartesianFibration
  obtain ⟨T, hT⟩ := exists_transport hc (fun _ => none : FinPtd.of.{u} n ⟶ FinPtd.of 0)
  obtain ⟨T', hT'⟩ := exists_transport hc (fun _ => none : FinPtd.of.{u} 0 ⟶ FinPtd.of 1)
  obtain ⟨F₀, -, -, -, G₀, -⟩ := hq.segal 0
  let z : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (Pi.lift (fun i : Fin 0 => i.elim0) ≫ G₀)
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := fun v => quasicategory_fibre q v
  refine ⟨T'.app _ z, ?_⟩
  have e₁ := (transport_comp hc (funext fun i => (hχ i).symm) hT hT' hH).symm.comp_left a
  have e₂ := (hq.areNaturallyEquivalent_fibre_zero (a ≫ T) (SSet.const z)).comp_right T'
  rw [Category.assoc, SSet.const_comp] at e₂
  exact e₁.trans e₂

variable {O : SSet.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}} {M : Set (O _⦋1⦌)}

/-- The vertices sending all edges to coCartesian edges are closed under pushforward in a
marked power. -/
theorem isPushforwardClosed_markedPowers_univ (hc : IsCoCartesianFibration q) :
    IsPushforwardClosed (markedPowers.proj q β M) {x | x.1 ∈ markedVertices q β Set.univ} :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  fun e he hx => isPushforwardClosed_markedVertices (M := Set.univ) hc e.1
    (isCoCartesianEdge_of_fullSubfamily (isCoCartesianFibration_powers hc)
      (isPushforwardClosed_markedVertices hc) he) hx

variable {C : SymmetricMonoidalInfinityCategory.{u}} {x₀ : O _⦋0⦌}
  {b : (markedPowers C.proj β M : SSet.{u}) _⦋0⦌}

/-- **Pairs in a marked power with an initial variable form a presentable category.** -/
theorem isPresentable_actionPairs_markedPowers [Quasicategory O]
    (hC : C.IsPresentablySymmetricMonoidal.{w}) (hβ : IsPartitionFamily β)
    (hx₀ : IsStronglyInitial x₀) (h₀ : β.app _ (x₀, NFin.pt 1) = NFin.pt 1)
    (hb : (markedPowers.proj C.proj β M).app _ b = NFin.pt 1)
    [Quasicategory (actionPairs (markedPowers.proj C.proj β M)
      {x | x.1 ∈ markedVertices C.proj β Set.univ} b : SSet.{u})] :
    InfinityCat.IsPresentable.{w} (actionPairs (markedPowers.proj C.proj β M)
      {x | x.1 ∈ markedVertices C.proj β Set.univ} b : SSet.{u}) := by
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  obtain ⟨ev, g, hg, -⟩ := exists_isEquivalence_actionPairs
    (isSymmetricMonoidal_markedPowers hq hβ) (isPushforwardClosed_markedPowers_univ hc) hb
  have := (hq.segal 1).choose_spec.2.1
  exact (hg.comp (isEquivalence_powerValue_initial hc hx₀ h₀ fun x => Iff.rfl)).isPresentable_iff.2
    hC.1.2

/-- **The tensor product of pairs in a marked power keeps weakly contractible colimits.** -/
theorem preservesColimitsOfShape_tensor_markedPowers [Quasicategory O]
    (hC : C.IsPresentablySymmetricMonoidal.{w}) (hβ : IsPartitionFamily β)
    (hx₀ : IsStronglyInitial x₀) (h₀ : β.app _ (x₀, NFin.pt 1) = NFin.pt 1)
    (hb : (markedPowers.proj C.proj β M).app _ b = NFin.pt 1) {K : SSet.{u}}
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : Canon.IsWeakEquivalence (toPt_o K))
    [Quasicategory (actionPairs (markedPowers.proj C.proj β M)
      {x | x.1 ∈ markedVertices C.proj β Set.univ} b : SSet.{u})] :
    PreservesColimitsOfShape K (actionPairs.tensor (markedPowers.proj C.proj β M)
      {x | x.1 ∈ markedVertices C.proj β Set.univ} b) := by
  intro h x hh
  have hx := hh.1
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := fun v => quasicategory_fibre C.proj v
  have hq' : IsSymmetricMonoidal (markedPowers.proj C.proj β M) :=
    isSymmetricMonoidal_markedPowers hq hβ
  have hc' := hq'.isCoCartesianFibration
  obtain ⟨ev, g, hg, hev₀, hev₁, hevT⟩ :=
    exists_isEquivalence_actionPairs hq' (isPushforwardClosed_markedPowers_univ hc) hb
  let A : SSet.{u} := actionPairs (markedPowers.proj C.proj β M)
    {x | x.1 ∈ markedVertices C.proj β Set.univ} b
  let a : A ⟶ (fibre (markedPowers.proj C.proj β M) (NFin.pt 1) : SSet.{u}) :=
    g ≫ (InfinityCat.fullSubcomplex _ _).ι
  let E : A ⟶ (fibre C.proj (NFin.pt 1) : SSet.{u}) := a ≫ powerValue x₀ h₀
  have hE : IsEquivalence E := by
    rw [show E = g ≫ _ ≫ powerValue x₀ h₀ from Category.assoc _ _ _]
    exact hg.comp (isEquivalence_powerValue_initial hc hx₀ h₀ fun y => Iff.rfl)
  refine isColimitCocone_fibre_markedPowers hc (ι₁_comp_comp_eq_const _ hx) fun o => ?_
  obtain ⟨Φ, hΦ, hΦe⟩ := hβ o
  have hpt : ∀ n, β.app _ (o, NFin.pt n) = NFin.pt (Φ.obj (FinPtd.of n)).card := fun n =>
    (congrArg (fun w => β.app _ (w, NFin.pt n)) (SSet.const_app_vertex o (NFin.pt n))).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦe _) (NFin.pt n) :).trans
        (show (nerveMap Φ).app _ (NFin.pt n) = NFin.pt (Φ.obj (FinPtd.of n)).card from
          ComposableArrows.ext₀ rfl))
  have hmap : ∀ {i j : ℕ} (φ : FinPtd.of.{u} i ⟶ FinPtd.of j),
      β.app _ (O.σ 0 o, (nerve.edgeMk φ).edge) = (nerve.edgeMk
        (Φ.map φ : FinPtd.of (Φ.obj (FinPtd.of i)).card ⟶
          FinPtd.of (Φ.obj (FinPtd.of j)).card)).edge := fun φ =>
    (congrArg (fun w => β.app _ (w, (nerve.edgeMk φ).edge))
      (const_app_one o (nerve.edgeMk φ).edge)).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦe _) _).trans (nerveMap_app_mk₁ Φ φ))
  let m := (Φ.obj (FinPtd.of.{u} 1)).card
  let m₂ := (Φ.obj (FinPtd.of.{u} 2)).card
  refine ⟨NFin.pt m, hpt 1, fun {t} f F hF => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = NFin.pt k :=
    ⟨((t : ComposableArrows FinPtd.{u} 0).obj 0).card, ComposableArrows.ext₀ rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : FinPtd.of.{u} m ⟶ FinPtd.of k, nerve.edgeMk φ = f :=
    ⟨nerve.homEquiv f, nerve.homEquiv.symm_apply_apply f⟩
  let e₂ : A ⟶ (fibre C.proj (NFin.pt m₂) : SSet.{u}) := ev ≫ powerValue o (hpt 2)
  -- the edge from the initial variable
  obtain ⟨e⟩ := hx₀.nonempty_edge o
  let f₀ : Edge (NFin.pt.{u} 1) (NFin.pt m) := Edge.mk (β.app _ (e.edge, NFin.{u}.σ 0 (NFin.pt 1)))
    ((δ_naturality_apply β 1 _).symm.trans ((congrArg (β.app _)
      (Prod.ext e.src_eq (δ_comp_σ_succ_apply (i := (0 : Fin 1)) (NFin.pt.{u} 1)))).trans h₀))
    ((δ_naturality_apply β 0 _).symm.trans ((congrArg (β.app _)
      (Prod.ext e.tgt_eq (δ_comp_σ_self_apply (i := (0 : Fin 1)) (NFin.pt.{u} 1)))).trans (hpt 1)))
  obtain ⟨c, hcf⟩ : ∃ c : FinPtd.of.{u} 1 ⟶ FinPtd.of m, nerve.edgeMk c = f₀ :=
    ⟨nerve.homEquiv f₀, nerve.homEquiv.symm_apply_apply f₀⟩
  obtain ⟨F₀, hF₀⟩ := hc.exists_isAssociatedFunctor f₀
  have he₀ : AreNaturallyEquivalent (E ≫ F₀) (a ≫ powerValue o (hpt 1)) := by
    rw [Category.assoc]
    exact areNaturallyEquivalent_powerValue_edge hc a e
      (fun y => (vertex_mem_fullSubcomplex_iff _).1 (g.app _ y).2 e.edge trivial) h₀ (hpt 1) rfl hF₀
  -- the members
  choose G hG using fun i => hc.exists_isAssociatedFunctor (NFin.rho.{u} m₂ i)
  have hmem : ∀ i, (∃ y, AreNaturallyEquivalent (e₂ ≫ G i) (SSet.const y)) ∨
      AreNaturallyEquivalent (e₂ ≫ G i) E ∧
        ∃ l, (Φ.map (FinPtd.rho 2 0) : FinPtd.of m₂ ⟶ FinPtd.of m) i = some l ∧
          c (0 : Fin 1) = some l := fun i => by
    obtain ⟨j, hj, -⟩ := (hΦ 2).2 i
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hj
    let ψ : FinPtd.of.{u} m₂ ⟶ FinPtd.of m := Φ.map (FinPtd.rho 2 j)
    have hψ : ψ ≫ FinPtd.rho m l = FinPtd.rho m₂ i := by
      funext i'
      change (ψ i').bind (FinPtd.rho m l) = FinPtd.rho m₂ i i'
      by_cases hi : i' = i
      · rw [hi, show ψ i = some l from hl]
        exact (if_pos rfl).trans (if_pos rfl).symm
      · refine Eq.trans ?_ (if_neg hi).symm
        rcases hψi : ψ i' with _ | l'
        · rfl
        · exact if_neg fun (hll : l' = l) => hi (((hΦ 2).1 j l).unique (hll ▸ hψi) hl)
    obtain ⟨P, hP⟩ := exists_transport hc ψ
    obtain ⟨R, hR⟩ := hc.exists_isAssociatedFunctor (NFin.rho.{u} m l)
    obtain ⟨P', hP'⟩ := hc'.exists_isAssociatedFunctor (NFin.rho.{u} 2 j)
    have hsplit : AreNaturallyEquivalent (e₂ ≫ G i) (ev ≫ P' ≫ powerValue o (hpt 1) ≫ R) := by
      refine ((transport_comp hc hψ hP hR (hG i)).symm.comp_left e₂).trans ?_
      have h := ((areNaturallyEquivalent_powerValue_comp hc hP' o (hpt 2) (hpt 1) (hmap _)
        hP).comp_left ev).comp_right R
      simpa only [e₂, Category.assoc] using h
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · have h₁ : AreNaturallyEquivalent (e₂ ≫ G i) (E ≫ F₀ ≫ R) := by
        refine hsplit.trans ?_
        have h := ((hev₀ P' hP').comp_right (powerValue o (hpt 1))).comp_right R
        have h' := he₀.symm.comp_right R
        simp only [a, Category.assoc] at h h'
        exact h.trans h'
      obtain ⟨H, hH⟩ := exists_transport hc (c ≫ FinPtd.rho m l)
      have h₂ := (transport_comp hc rfl (φ := c)
        (show IsAssociatedFunctor C.proj (nerve.edgeMk c) F₀ from hcf ▸ hF₀) hR hH).comp_left E
      by_cases hcl : c (0 : Fin 1) = some l
      · refine Or.inr ⟨h₁.trans (h₂.trans ?_), l, hl, hcl⟩
        have hid : c ≫ FinPtd.rho m l = 𝟙 (FinPtd.of.{u} 1) := funext fun (z : Fin 1) => by
          rw [Subsingleton.elim z 0]
          change (c (0 : Fin 1)).bind (FinPtd.rho m l) = some 0
          rw [hcl]
          exact if_pos rfl
        have h₃ := (hid ▸ hH : IsAssociatedFunctor C.proj (nerve.edgeMk (𝟙 (FinPtd.of.{u} 1))) H)
          |>.areNaturallyEquivalent_edgeMk_id hc
        exact (congrArg (AreNaturallyEquivalent _) (Category.comp_id E)).mp (h₃.comp_left E)
      · obtain ⟨y, hy⟩ := exists_areNaturallyEquivalent_const_of_eq_none hq
          (χ := c ≫ FinPtd.rho m l) (fun (z : Fin 1) => by
            rw [Subsingleton.elim z 0]
            change (c (0 : Fin 1)).bind (FinPtd.rho m l) = none
            rcases hc0 : c (0 : Fin 1) with _ | l'
            · rfl
            · exact if_neg fun (hll : l' = l) => hcl (hll ▸ hc0)) hH E
        exact Or.inl ⟨y, h₁.trans (h₂.trans hy)⟩
    · have h := ((hev₁ P' hP').comp_right (powerValue o (hpt 1))).comp_right R
      simp only [Category.assoc] at h
      exact Or.inl ⟨_, hsplit.trans ((congrArg (AreNaturallyEquivalent _)
        (SSet.const_comp _ (powerValue o (hpt 1) ≫ R))).mp h)⟩
  have hEh : IsColimitCocone (h ≫ E) (E.app _ x) := (hE.isColimitCocone_comp_iff hx).2 hh
  have hcol : ∀ i, IsColimitCocone ((h ≫ e₂) ≫ G i) ((G i).app _ (e₂.app _ x)) := fun i => by
    rcases hmem i with ⟨y, hy⟩ | ⟨hy, -⟩
    · have h' : IsColimitCocone (h ≫ SSet.const y) ((SSet.const y : A ⟶ _).app _ x) := by
        rw [comp_const, SSet.const_app_vertex]
        exact isColimitCocone_iff_isColimitCylinder.2 (isColimitCylinder_const_of_contractible hK y)
      have h'' := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hy hx).2 h'
      rw [Category.assoc]
      exact h''
    · have h'' := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hy hx).2 hEh
      rw [Category.assoc]
      exact h''
  have hd : ∀ i i', i ≠ i' →
      (∃ y, AreNaturallyEquivalent (ι₀ ≫ (h ≫ e₂) ≫ G i) (SSet.const y)) ∨
        ∃ y, AreNaturallyEquivalent (ι₀ ≫ (h ≫ e₂) ≫ G i') (SSet.const y) := fun i i' hii' => by
    have hconst : ∀ i, (∃ y, AreNaturallyEquivalent (e₂ ≫ G i) (SSet.const y)) →
        ∃ y, AreNaturallyEquivalent (ι₀ ≫ (h ≫ e₂) ≫ G i) (SSet.const y) := fun i ⟨y, hy⟩ => by
      refine ⟨y, ?_⟩
      have h' := hy.comp_left (ι₀ ≫ h)
      rw [comp_const] at h'
      simpa only [Category.assoc] using h'
    rcases hmem i with h₁ | ⟨-, l, hl, hcl⟩
    · exact Or.inl (hconst i h₁)
    rcases hmem i' with h₂ | ⟨-, l', hl', hcl'⟩
    · exact Or.inr (hconst i' h₂)
    obtain rfl : l = l' := Option.some_injective _ (hcl.symm.trans hcl')
    exact absurd (((hΦ 2).1 0 l).unique hl hl') hii'
  obtain ⟨-, hslots⟩ := isColimitCocone_of_slots hC hKs hK hG (k := h ≫ e₂)
    (x := e₂.app _ x) (ι₁_comp_comp_eq_const e₂ hx) hcol hd
  obtain ⟨T, hT⟩ := hc'.exists_isAssociatedFunctor (NFin.fold.{u} 2)
  let ω : FinPtd.of.{u} m₂ ⟶ FinPtd.of m := Φ.map (FinPtd.fold 2)
  obtain ⟨W, hW⟩ := exists_transport hc ω
  obtain ⟨U, hU⟩ := exists_transport hc (ω ≫ φ)
  have e₃ : AreNaturallyEquivalent (e₂ ≫ U) (actionPairs.tensor (markedPowers.proj C.proj β M)
      {x | x.1 ∈ markedVertices C.proj β Set.univ} b ≫ powerValue o (hpt 1) ≫ F) := by
    refine ((transport_comp hc rfl hW hF hU).symm.comp_left e₂).trans ?_
    have h₁ := ((areNaturallyEquivalent_powerValue_comp hc hT o (hpt 2) (hpt 1) (hmap _)
      hW).comp_left ev).comp_right F
    have h₂ := ((hevT T hT).comp_right (powerValue o (hpt 1))).comp_right F
    simp only [e₂, Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have h' := hslots (nerve.edgeMk (ω ≫ φ)) U hU
  have h'' := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e₃ hx).1
    ((congrArg (IsColimitCocone · _) (Category.assoc h e₂ U)).mp h')
  exact (congrArg (IsColimitCocone · _) (Category.assoc h _ _)).mpr h''

/-- **Pairs in the power along the slice over a cube are linear**: they form a presentable
category, the objects have small fillers and the tensor product keeps small weakly contractible
colimits. -/
theorem exists_linear_actionPairs (d : ℕ) {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    (σ : (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1}))
    (hσ : ∀ x, (cubeFamilies.proj.{1} d).app _ (σ.app _ x).1 = NFin.pt 1)
    (t : altSlice σ ⟶ (cubeFamilies.{1} d : SSet.{1}))
    (ht : t = altSlice.forget σ ≫ (singleCubes.{1} d).ι)
    (b : (markedPowers C.proj (smashPairing (t ≫ cubeFamilies.proj.{1} d))
      (inertOver (cubeFamilies.proj.{1} d) t) : SSet.{1}) _⦋0⦌)
    (hb : (markedPowers.proj C.proj _ _).app _ b = NFin.pt 1) :
    let q' := markedPowers.proj C.proj (smashPairing (t ≫ cubeFamilies.proj.{1} d))
      (inertOver (cubeFamilies.proj.{1} d) t)
    let Alg : Set _ :=
      {x | x.1 ∈ markedVertices C.proj (smashPairing (t ≫ cubeFamilies.proj.{1} d)) Set.univ}
    ∀ [SSet.Quasicategory (actionPairs q' Alg b : SSet.{1})],
    InfinityCat.IsPresentable.{0} (actionPairs q' Alg b : SSet.{1}) ∧
      HasSmallFillers.{0} (InfinityCat.fibre q' (NFin.pt 1) : SSet.{1}) ∧
      ∀ (K : SSet.{1}), (∀ n, Small.{0} (K.obj n)) → Canon.IsWeakEquivalence (toPt_o K) →
        PreservesColimitsOfShape K (actionPairs.tensor q' Alg b) := by
  intro q' Alg _
  have hP := isPresentablySymmetricMonoidal_of_isTensorPresentable hC
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (singleCubes.{1} d : SSet.{1}) := quasicategory_fullSubcomplex _
  have : Quasicategory (altSlice σ) := altSlice.quasicategory σ
  have hσc : σ = SSet.const (SSet.yonedaEquiv σ) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  obtain ⟨x₀, hx₀, hfx⟩ : ∃ x₀ : (altSlice σ) _⦋0⦌, IsStronglyInitial x₀ ∧
      (altSlice.forget σ).app _ x₀ = SSet.yonedaEquiv σ := by
    rw [hσc, SSet.yonedaEquiv_const]
    exact ⟨_, HomInitial.isStronglyInitial_identity _, SSet.yonedaEquiv_const _⟩
  let p := t ≫ cubeFamilies.proj.{1} d
  have h₀ : (smashPairing p).app _ (x₀, NFin.pt 1) = NFin.pt 1 := by
    have hp : p.app _ x₀ = NFin.pt 1 := by
      subst ht
      refine Eq.trans ?_ (hσ (stdSimplex.objEquiv.symm (𝟙 _)))
      exact congrArg (fun w => (cubeFamilies.proj.{1} d).app _ w.1) hfx
    exact (congrArg (fun w : NFin.{1} _⦋0⦌ =>
      (smashPairing (𝟙 NFin.{1})).app (op ⦋0⦌) (w, NFin.pt 1)) hp).trans
        (ComposableArrows.ext₀ rfl)
  have hβ : IsPartitionFamily (smashPairing p) := isPartitionFamily_braiding_smashProj p
  exact ⟨isPresentable_actionPairs_markedPowers hP hβ hx₀ h₀ hb,
    hasSmallFillers_fibre_slicePowers hC σ _ _,
    fun K hKs hK => preservesColimitsOfShape_tensor_markedPowers hP hβ hx₀ h₀ hb hKs hK⟩

end FieldTheoryResults.DefectTriple

end

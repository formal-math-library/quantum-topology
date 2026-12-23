/-
The product of Khovanov homology along a union of records.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.BarNatan.Union.ProductNatural
import Canon.Lasagna.KhovanovTheory.Proofs.IntegralFunctor
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The product of Khovanov homology along a union

Over a commutative ring that is flat over the integers the Khovanov homology of a union of two
records receives a product from those of the parts, natural in chain maps given by entries; over a
field of characteristic zero the products are the Künneth isomorphism.

## Main definitions and results

* `Lasagna.entriesMap`: the map of Khovanov homology of a chain map given by entries.
* `Lasagna.khProduct`: the product.
* `Lasagna.bijective_khProduct`, `Lasagna.khProduct_mem_khPart`;
* `Lasagna.khProduct_natural_still`, `khProduct_swap`, `khProduct_assoc`,
  `khProduct_of_empty`.
-/

open BarNatan CategoryTheory TensorProduct
open scoped DirectSum

noncomputable section

namespace Lasagna

open OrientedTangleDiagram (Union)

variable (so : StateOrders)

/-- The map of Khovanov homology of a chain map given by entries. -/
abbrev entriesMap {X X' : OrientedTangleDiagram []}
    {f : ∀ (a : X.State) (b : X'.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X'.smoothing b)}
    (hf : IsChainMap X X' f) (r : ℤ) : khTotal so X r →ₗ[ℤ] khTotal so X' r :=
  ((homology khFunctor r).map ((KomH.quotient (Mat_ (Cob3l 0))).map
    (bracketMap X X' (so X) (so X') f hf))).hom

variable (k : Type) [CommRing k] [Module.Flat ℤ k] {X Y Z X' Y' Z' : OrientedTangleDiagram []}

/-- Khovanov homology with coefficients in `k` as the homology of the complex over `k`. -/
abbrev khBaseChange (X : OrientedTangleDiagram []) (r : ℤ) :
    k ⊗[ℤ] khTotal so X r ≃ₗ[k] (X.chainsOver k (so X)).homology r :=
  tqftHomologyBaseChange k ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩ r

/-- **The product of Khovanov homology along a union.** -/
def khProduct (u : Union X Y Z) (p q n : ℤ) (h : p + q = n) :
    k ⊗[ℤ] khTotal so X p →ₗ[k] k ⊗[ℤ] khTotal so Y q →ₗ[k] k ⊗[ℤ] khTotal so Z n :=
  (((u.isPairing k (so X) (so Y) (so Z)).cross p q n h).compl₁₂
      (khBaseChange so k X p).toLinearMap (khBaseChange so k Y q).toLinearMap).compr₂
    (khBaseChange so k Z n).symm.toLinearMap

/-- In the homology over `k` the product is the product of classes. -/
theorem khBaseChange_khProduct (u : Union X Y Z) (p q n : ℤ) (h : p + q = n)
    (x : k ⊗[ℤ] khTotal so X p) (y : k ⊗[ℤ] khTotal so Y q) :
    khBaseChange so k Z n (khProduct so k u p q n h x y) =
      (u.isPairing k (so X) (so Y) (so Z)).cross p q n h (khBaseChange so k X p x)
        (khBaseChange so k Y q y) :=
  (khBaseChange so k Z n).apply_symm_apply _

/-- The base change carries the map of entries to the map over `k`. -/
theorem khBaseChange_entriesMap
    {f : ∀ (a : X.State) (b : X'.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X'.smoothing b)}
    (hf : IsChainMap X X' f) (r : ℤ) (x : k ⊗[ℤ] khTotal so X r) :
    khBaseChange so k X' r ((entriesMap so hf r).baseChange k x) =
      (HomologicalComplex.homologyMap (OrientedTangleDiagram.mapOver k (so X) (so X')
        (bracketMap X X' (so X) (so X') f hf)) r).hom (khBaseChange so k X r x) :=
  tqftHomologyBaseChange_naturality k _ r x

/-- **A map beside a still part**: if the entries between the unions are those of the first part
beside the identity, with the sign of an interaction and the signs of the states, then the map
of the union is a sign times the map of the first part beside the identity. -/
theorem khProduct_natural_still (u : Union X Y Z) (w : Union X' Y Z')
    {f : ∀ (a : X.State) (b : X'.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X'.smoothing b)}
    (hf : IsChainMap X X' f)
    {g : ∀ (a : Z.State) (b : Z'.State), Cob3l.of (Z.smoothing a) ⟶ Cob3l.of (Z'.smoothing b)}
    (hg : IsChainMap Z Z' g)
    (hne : ∀ s t s' t', t ≠ t' → ∀ S T S' T',
      Cob3l.khovanovCoeff (g (u.state s t) (w.state s' t')) (u.loops S T) (w.loops S' T') = 0)
    (heq : ∀ s t s' S T S' T',
      Cob3l.khovanovCoeff (g (u.state s t) (w.state s' t)) (u.loops S T) (w.loops S' T') =
        (-1) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) * u.stateSign s t *
          w.stateSign s' t * Cob3l.khovanovCoeff (f s s') S S' * if T = T' then 1 else 0)
    (p q n : ℤ) (h : p + q = n) (x : k ⊗[ℤ] khTotal so X p) (y : k ⊗[ℤ] khTotal so Y q) :
    (entriesMap so hg n).baseChange k (khProduct so k u p q n h x y) =
      (((-1) ^ ((X.numNegative + X'.numNegative) * Y.numNegative) * u.orientedSign *
          w.orientedSign : ℤ) : k) •
        khProduct so k w p q n h ((entriesMap so hf p).baseChange k x) y := by
  refine (khBaseChange so k Z' n).injective ?_
  rw [khBaseChange_entriesMap, khBaseChange_khProduct, map_smul, khBaseChange_khProduct,
    khBaseChange_entriesMap]
  refine ((u.isPairing k (so X) (so Y) (so Z)).cross_naturality
    (w.isPairing k (so X') (so Y) (so Z'))
    (OrientedTangleDiagram.mapOver k (so X) (so X') (bracketMap X X' (so X) (so X') f hf)) (𝟙 _)
    (OrientedTangleDiagram.mapOver k (so Z) (so Z') (bracketMap Z Z' (so Z) (so Z') g hg))
    ((((-1) ^ ((X.numNegative + X'.numNegative) * Y.numNegative) * u.orientedSign *
      w.orientedSign : ℤ)) : k) p q n h (fun a b => ?_) _ _).trans ?_
  · exact OrientedTangleDiagram.Union.pairing_natural_still k _ _ _ _ _ w hf hg hne heq p q n h a b
  · rw [HomologicalComplex.homologyMap_id]
    rfl

/-- **Exchanging the parts** gives the Koszul sign. -/
theorem khProduct_swap (u : Union X Y Z) (p q n : ℤ) (h : p + q = n) (h' : q + p = n)
    (x : k ⊗[ℤ] khTotal so X p) (y : k ⊗[ℤ] khTotal so Y q) :
    khProduct so k u p q n h x y =
      (((p * q).negOnePow : ℤ) : k) • khProduct so k u.swap q p n h' y x := by
  refine (khBaseChange so k Z n).injective ?_
  rw [map_smul, khBaseChange_khProduct, khBaseChange_khProduct]
  have := (u.isPairing k (so X) (so Y) (so Z)).cross_swap
    (u.swap.isPairing k (so Y) (so X) (so Z)) (𝟙 _) (𝟙 _) (𝟙 _)
    ((((p * q).negOnePow : ℤ)) : k) p q n h h'
    (fun a b => u.pairing_swap k (so X) (so Y) (so Z) p q n h h' a b)
    (khBaseChange so k X p x) (khBaseChange so k Y q y)
  simpa [HomologicalComplex.homologyMap_id] using this

/-- **The product is associative.** -/
theorem khProduct_assoc {U V W : OrientedTangleDiagram []} (v : Union U W Z) (u₀ : Union X Y U)
    (u' : Union Y W V) (p q t pq qt n : ℤ) (h₁ : p + q = pq) (h₂ : pq + t = n) (h₃ : q + t = qt)
    (h₄ : p + qt = n) (x : k ⊗[ℤ] khTotal so X p) (y : k ⊗[ℤ] khTotal so Y q)
    (z : k ⊗[ℤ] khTotal so W t) :
    khProduct so k v pq t n h₂ (khProduct so k u₀ p q pq h₁ x y) z =
      khProduct so k (OrientedTangleDiagram.Union.assoc v u₀ u') p qt n h₄ x
        (khProduct so k u' q t qt h₃ y z) := by
  refine (khBaseChange so k Z n).injective ?_
  rw [khBaseChange_khProduct, khBaseChange_khProduct, khBaseChange_khProduct,
    khBaseChange_khProduct]
  have := CochainComplex.IsPairing.cross_assoc (u₀.isPairing k (so X) (so Y) (so U))
    (v.isPairing k (so U) (so W) (so Z)) (u'.isPairing k (so Y) (so W) (so V))
    ((OrientedTangleDiagram.Union.assoc v u₀ u').isPairing k (so X) (so V) (so Z))
    (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (1 : k) p q t pq qt n h₁ h₂ h₃ h₄
    (fun a b c => ((OrientedTangleDiagram.Union.pairing_assoc k (so X) (so Y) (so Z) v u₀ u'
      (so U) (so W) (so V) p q t pq qt n h₁ h₂ h₃ h₄ a b c).trans (one_smul k _).symm))
    (khBaseChange so k X p x) (khBaseChange so k Y q y) (khBaseChange so k W t z)
  simpa [HomologicalComplex.homologyMap_id] using this

/-- The state of zeros of a record without crossings, with no loop marked. -/
def emptyLayer (X : OrientedTangleDiagram []) (hn : X.numCrossings = 0) : X.EnhancedLayer 0 :=
  ⟨⟨fun _ => false, by
    rw [show cubeHeight (fun _ : Fin X.numCrossings => false) = 0 by simp [cubeHeight],
      show X.numNegative = 0 from
        Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp [hn]))]
    rfl⟩, ∅⟩

omit [Module.Flat ℤ k] in
/-- The chains in degree one of a record without crossings vanish. -/
theorem subsingleton_chainsOver_one (X : OrientedTangleDiagram []) (hn : X.numCrossings = 0) :
    Subsingleton ((X.chainsOver k (so X)).X 1) := by
  have : IsEmpty (X.EnhancedLayer 1) := ⟨fun a => by
    have h1 := a.1.2
    have h2 : cubeHeight a.1.1 ≤ X.numCrossings :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    omega⟩
  exact (OrientedTangleDiagram.stateBasis k (so X) 1).repr.toEquiv.subsingleton

/-- The class of the empty record. -/
def khUnit (X : OrientedTangleDiagram []) (hn : X.numCrossings = 0) : k ⊗[ℤ] khTotal so X 0 :=
  (khBaseChange so k X 0).symm (((X.chainsOver k (so X)).homologyπ 0).hom
    ((X.chainsOver k (so X)).cyclesMk
      (OrientedTangleDiagram.stateBasis k (so X) 0 (emptyLayer X hn)) 1 (by simp)
      (@Subsingleton.elim _ (subsingleton_chainsOver_one so k X hn) _ _)))

/-- **An empty first part is a unit**, up to the sign of the records. -/
theorem khProduct_of_empty (u : Union X Y Z) (hn : X.numCrossings = 0) (hl : X.arcs.loops = 0)
    (q : ℤ) (h : 0 + q = q) (y : k ⊗[ℤ] khTotal so Y q) :
    khProduct so k u 0 q q h (khUnit so k X hn) y =
      (u.orientedSign : k) • (entriesMap so (isChainMap_relabelEntry (u.crossingOfEmpty hn)
        (fun _ => 0) (u.loopOfEmpty hl) (u.isRelabelling_of_empty hn hl).1
        (u.isRelabelling_of_empty hn hl).2.1) q).baseChange k y := by
  refine (khBaseChange so k Z q).injective ?_
  rw [khBaseChange_khProduct, map_smul, khBaseChange_entriesMap, khUnit,
    LinearEquiv.apply_symm_apply]
  obtain ⟨b, hb⟩ := CochainComplex.IsPairing.exists_homologyπ_eq _ q (khBaseChange so k Y q y)
  rw [← hb]
  obtain ⟨z, hz⟩ := (u.isPairing k (so X) (so Y) (so Z)).exists_cycle 0 q q h
    ((X.chainsOver k (so X)).cyclesMk
      (OrientedTangleDiagram.stateBasis k (so X) 0 (emptyLayer X hn)) 1 (by simp)
      (@Subsingleton.elim _ (subsingleton_chainsOver_one so k X hn) _ _)) b
  rw [(u.isPairing k (so X) (so Y) (so Z)).cross_homologyπ 0 q q h _ b z hz,
    CochainComplex.IsPairing.homologyMap_homologyπ, ← map_smul]
  refine congrArg _ ((ModuleCat.mono_iff_injective ((Z.chainsOver k (so Z)).iCycles q)).1
    inferInstance ?_)
  rw [map_smul, CochainComplex.IsPairing.iCycles_cyclesMap, hz]
  have hi : ((X.chainsOver k (so X)).iCycles 0).hom ((X.chainsOver k (so X)).cyclesMk
      (OrientedTangleDiagram.stateBasis k (so X) 0 (emptyLayer X hn)) 1 (by simp)
      (@Subsingleton.elim _ (subsingleton_chainsOver_one so k X hn) _ _)) =
      OrientedTangleDiagram.stateBasis k (so X) 0 (emptyLayer X hn) :=
    HomologicalComplex.i_cyclesMk (X.chainsOver k (so X)) _ 1 (by simp) _
  refine (congrArg (fun e => u.pairing k (so X) (so Y) (so Z) 0 q q h e _) hi).trans ?_
  exact u.pairing_of_empty k (so X) (so Y) (so Z) hn hl _ q h _

/-- **Degrees add**: the product of parts of degrees `i` and `j` is in the part of degree
`i + j`. -/
theorem khProduct_mem_khPart (u : Union X Y Z) (p q n : ℤ) (h : p + q = n) (i j : ℤ)
    (x : k ⊗[ℤ] khTotal so X p) (hx : x ∈ (khPart so X p i).baseChange k)
    (y : k ⊗[ℤ] khTotal so Y q) (hy : y ∈ (khPart so Y q j).baseChange k) :
    khProduct so k u p q n h x y ∈ (khPart so Z n (i + j)).baseChange k := by
  have hx' : khBaseChange so k X p x ∈ _ := Submodule.mem_map_of_mem
    (f := (khBaseChange so k X p).toLinearMap) hx
  have hy' : khBaseChange so k Y q y ∈ _ := Submodule.mem_map_of_mem
    (f := (khBaseChange so k Y q).toLinearMap) hy
  simp only [khPart, khovanovHomologyPart] at hx' hy' ⊢
  obtain ⟨a, ha, hax⟩ := (map_tqftHomologyBaseChange_homologyPart k
    ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) p _).le hx'
  obtain ⟨b, hb, hby⟩ := (map_tqftHomologyBaseChange_homologyPart k
    ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))) q _).le hy'
  obtain ⟨z, hz⟩ := (u.isPairing k (so X) (so Y) (so Z)).exists_cycle p q n h a b
  have hdeg : (i - (p + X.numPositive - X.numNegative)) + (j - (q + Y.numPositive - Y.numNegative)) =
      i + j - (n + Z.numPositive - Z.numNegative) := by
    rw [u.numPositive_eq, u.numNegative_eq]
    push_cast
    omega
  have hz' := u.pairing_mem_homogeneousChainsOver k (so X) (so Y) (so Z) p q n h _ _ _ ha _ hb
  rw [hdeg, ← hz] at hz'
  have hmem : khBaseChange so k Z n (khProduct so k u p q n h x y) ∈ homologyPartOver k
      ((toKob 0).obj (khovanovBracket Z Fin.instLinearOrder (so Z))) n
      (i + j - (n + Z.numPositive - Z.numNegative)) := by
    rw [khBaseChange_khProduct]
    refine ⟨z, hz', ?_⟩
    rw [← hax, ← hby]
    exact ((u.isPairing k (so X) (so Y) (so Z)).cross_homologyπ p q n h a b z hz).symm
  obtain ⟨w, hw, he⟩ := (map_tqftHomologyBaseChange_homologyPart k
    ((toKob 0).obj (khovanovBracket Z Fin.instLinearOrder (so Z))) n _).ge hmem
  exact (khBaseChange so k Z n).injective he ▸ hw

section Kunneth

variable (K : Type) [Field K] [CharZero K]

/-- **Künneth**: over a field of characteristic zero the products of all degrees of sum `c` are bijective. -/
theorem bijective_khProduct (u : Union X Y Z) (c : ℤ) :
    Function.Bijective (DirectSum.toModule K ℤ (K ⊗[ℤ] khTotal so Z c) fun a =>
      TensorProduct.lift (khProduct so K u a (c - a) c (add_sub_cancel a c)) :
      (⨁ a : ℤ, (K ⊗[ℤ] khTotal so X a) ⊗[K] (K ⊗[ℤ] khTotal so Y (c - a))) →ₗ[K]
        K ⊗[ℤ] khTotal so Z c) := by
  let E := DirectSum.congrLinearEquiv (R := K) fun a : ℤ =>
    TensorProduct.congr (khBaseChange so K X a) (khBaseChange so K Y (c - a))
  have hb := (u.isBasedPairing K (so X) (so Y) (so Z)).bijective_cross c
  refine (Function.Bijective.of_comp_iff' (khBaseChange so K Z c).bijective _).1 ?_
  refine (congrArg Function.Bijective ?_).mp (hb.comp E.bijective)
  refine funext fun d => ?_
  show ((DirectSum.toModule K ℤ _ fun a => TensorProduct.lift _) ∘ₗ E.toLinearMap) d =
    ((khBaseChange so K Z c).toLinearMap ∘ₗ _) d
  refine LinearMap.congr_fun (DirectSum.linearMap_ext K fun a => TensorProduct.ext' fun x y => ?_) d
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E, DirectSum.toModule_lof,
    TensorProduct.lift.tmul, khBaseChange_khProduct]
  rw [DirectSum.coe_congrLinearEquiv]
  erw [DirectSum.lmap_lof]
  simp only [LinearEquiv.coe_coe, TensorProduct.congr_tmul, DirectSum.toModule_lof,
    TensorProduct.lift.tmul]
  rfl

end Kunneth

end Lasagna

end

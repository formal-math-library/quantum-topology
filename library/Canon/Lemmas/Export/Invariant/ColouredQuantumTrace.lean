import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Export.Invariant.PairingExponent
import Canon.Lemmas.Export.Invariant.WeylStabilisation
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The quantum trace of a braid in a family of Weyl modules

On a finite family of Weyl modules of dominant weights the crossing of the quantum trace of a braid
is the crossing of their product, and it is the same for all reduced words of the longest element.
So every braid has exactly one quantum trace, and a stabilisation multiplies it by a power of the
root of the parameter.

## Main results

* `Export.weylCrossing_eq_of_isLongestWord`: independence of the reduced word.
* `Export.exists_isBraidQuantumTrace`: existence of the quantum trace.
* `Export.IsBraidQuantumTrace.stabilisation`: the quantum trace of a stabilised braid.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {J : Type*} [Fintype J]
  [DecidableEq J] {g : J → I → ℤ} {k : Type*} [CommRing k] {ζ s : kˣ}

omit [DecidableEq I] [DecidableEq J] in
/-- A weight projection of a product of Weyl modules is the product of their projections. -/
theorem weightProj_weylAction (x : I → ℤ) :
    weightProj (weylAction C g k ζ) x = ColouredBraid.diagonal fun j =>
      weightProj (Tilting.WeylModule.action C k ζ (g j)) x := by
  classical
  refine LinearMap.ext fun u => funext fun j => ?_
  have hσ := Tilting.WeylModule.isTypeOne C k ζ (g j)
  have hf : Hopf.IsRepHom (weylAction C g k ζ) (Tilting.WeylModule.action C k ζ (g j))
      (LinearMap.proj (R := k) j) := fun a => LinearMap.ext fun v => rfl
  show LinearMap.proj (R := k) j (weightProj (weylAction C g k ζ) x u) =
    weightProj (Tilting.WeylModule.action C k ζ (g j)) x (LinearMap.proj (R := k) j u)
  refine (isTypeOne_weylAction (g := g) k ζ).induction
    (p := fun u => LinearMap.proj (R := k) j (weightProj (weylAction C g k ζ) x u) =
      weightProj (Tilting.WeylModule.action C k ζ (g j)) x (LinearMap.proj (R := k) j u))
    (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) (fun y u hu => ?_) u
  rw [(isTypeOne_weylAction (g := g) k ζ).weightProj_apply_eq_ite hu x,
    hσ.weightProj_apply_eq_ite (map_weightSpace_le hf y ⟨u, hu, rfl⟩) x]
  split_ifs
  · rfl
  · rw [map_zero]

omit [DecidableEq J] in
/-- The crossing of a family of Weyl modules is the crossing of their product. -/
theorem crossing_eq_weylCrossing (w : List I) :
    ColouredBraid.crossing C s (fun j => Tilting.WeylModule.action C k ζ (g j)) w =
      weylCrossing C g k ζ s w := by
  have hP : (fun x : I → ℤ => ColouredBraid.diagonal fun j =>
      weightProj (Tilting.WeylModule.action C k ζ (g j)) x) = weightProj (weylAction C g k ζ) :=
    funext fun x => (weightProj_weylAction x).symm
  simp only [ColouredBraid.crossing]
  rw [hP]
  rfl

/-- The crossing does not depend on the reduced word of the longest element. -/
theorem weylCrossing_eq_of_isLongestWord (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i)
    (hs : s ^ C.formDenominator = ζ) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : weylCrossing C g k ζ s w = weylCrossing C g k ζ s w' := by
  obtain ⟨n, ⟨b⟩⟩ := exists_latticeBases hC hg
  have hq := genericIndexRoot_pow_ne_one (C := C) hC
  have hroot : genericRoot C ^ C.formDenominator = genericIndexRoot C ^ C.index :=
    genericIndexRoot_zpow_index.symm
  have hfield : weylCrossing C g (RatFunc ℚ) (genericIndexRoot C ^ C.index) (genericRoot C) w =
      weylCrossing C g (RatFunc ℚ) (genericIndexRoot C ^ C.index) (genericRoot C) w' := by
    rw [weylCrossing_genericRoot hC hw, weylCrossing_genericRoot hC hw']
    unfold RestrictedUq.braiding
    rw [rMatrix_eq_rMatrixAlong _ _ _ hw, rMatrix_eq_rMatrixAlong _ _ _ hw',
      rMatrixAlong_eq_of_isLongestWord_of_isDomain two_ne_zero hq (isTypeOne_weylAction _ _)
        (isTypeOne_weylAction _ _) (piBasis (RatFunc ℚ) _ g b) (piBasis (RatFunc ℚ) _ g b) hw hw']
  have hlattice : weylCrossing C g _ (rootUnit ^ C.formDenominator) rootUnit w =
      weylCrossing C g _ (rootUnit ^ C.formDenominator) rootUnit w' :=
    (isBaseChangeAlong_weylCrossing b hC hroot w).eq_of_injective
      (rootEval_genericRoot_injective hC) (hfield ▸ isBaseChangeAlong_weylCrossing b hC hroot w')
  exact (isBaseChangeAlong_weylCrossing b hC hs w).eq
    (hlattice ▸ isBaseChangeAlong_weylCrossing b hC hs w')

omit [DecidableEq I] [DecidableEq J] in
/-- The exponent of the coloured invariants at `x` and `x + 2ρ` is that of the kink. -/
theorem pairingExponent_add_two [DecidableEq I] (hC : C.IsFiniteType) (x : I → ℤ) :
    pairingExponent C x (fun i => x i + 2) = twistExponent C x := by
  rw [show (fun i => x i + 2) = x + (2 : ℤ) • C.rho from rfl, pairingExponent_comm,
    pairingExponent_add_left hC, pairingExponent_smul_left hC, pairingExponent_comm C.rho]
  rfl

omit [Fintype J] [DecidableEq J] in
/-- When the crossing is invertible and the generators act under a homomorphism from the braid
group by it, the operator of a word is the image of the braid of the word. -/
theorem wordOperator_eq {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    [Module.Free k (∀ j, V j)] [Module.Finite k (∀ j, V j)]
    {a : ∀ j, RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V j)} {n : ℕ}
    {w : List I} (hu : IsUnit (ColouredBraid.crossing C s a w))
    {φ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n (∀ j, V j)))ˣ}
    (hφ : ∀ i, (φ (Braid.BraidGroup.σ i)).val =
      YangBaxter.adjacentSite k (∀ j, V j) n i (ColouredBraid.crossing C s a w))
    (L : List (Fin (n - 1) × Bool)) :
    ColouredBraid.wordOperator C s a w L =
      (φ (Braid.BraidGroup.mk n (FreeGroup.mk L))).val := by
  induction L with
  | nil =>
    simp only [ColouredBraid.wordOperator, List.map_nil, List.prod_nil, ← FreeGroup.one_eq_mk,
      map_one, Units.val_one]
  | cons l L ih =>
    have hl : ColouredBraid.letterOperator C s a w l =
        (φ (Braid.BraidGroup.mk n (FreeGroup.mk [l]))).val := by
      obtain ⟨i, b⟩ := l
      cases b with
      | true => exact (hφ i).symm
      | false =>
        obtain ⟨u, hu⟩ := hu
        have hi : φ (Braid.BraidGroup.σ i) = Units.map
            (YangBaxter.adjacentSite k (∀ j, V j) n i : Module.End k _ →* Module.End k _) u :=
          Units.ext (by rw [hφ i, ← hu]; rfl)
        change _ = (φ (Braid.BraidGroup.σ i)⁻¹).val
        rw [map_inv, hi, ← map_inv, ColouredBraid.letterOperator, ← hu, Ring.inverse_unit]
        rfl
    rw [ColouredBraid.wordOperator, List.map_cons, List.prod_cons, hl, ← Units.val_mk (φ _).val]
    rw [show (L.map (ColouredBraid.letterOperator C s a w)).prod =
      ColouredBraid.wordOperator C s a w L from rfl, ih]
    rw [show FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L from rfl, map_mul, map_mul,
      Units.val_mul]

omit [Fintype J] [DecidableEq J] in
/-- The quantum trace is the trace under an action of the braid group by the crossing. -/
theorem IsBraidQuantumTrace.eq_trace {V : J → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module k (V j)] [Module.Free k (∀ j, V j)] [Module.Finite k (∀ j, V j)]
    {a : ∀ j, RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V j)} {n : ℕ}
    {β : Braid.BraidGroup n} {col : Fin n → J} {x : k}
    (hx : IsBraidQuantumTrace C s a β col x) {w : List I} (hw : C.IsLongestWord w)
    {φ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n (∀ j, V j)))ˣ}
    (hφ : ∀ i, (φ (Braid.BraidGroup.σ i)).val =
      YangBaxter.adjacentSite k (∀ j, V j) n i (ColouredBraid.crossing C s a w)) :
    x = LinearMap.trace k (⨂[k]^n (∀ j, V j)) ((φ β).val *
      PiTensorProduct.map fun p => ColouredBraid.pivot C a (col p)) := by
  obtain ⟨u, hu⟩ := hx.2.2.2 w hw
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective (Braid.artinRelators n) β
  obtain ⟨L, rfl⟩ := Quot.exists_rep g
  rw [hu L rfl, wordOperator_eq u hφ]
  rfl

omit [DecidableEq J] in
/-- Every braid has a quantum trace in a family of Weyl modules of dominant weights, for every
colouring constant on the cycles of its permutation. -/
theorem exists_isBraidQuantumTrace [Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j))]
    [Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) (hs : s ^ C.formDenominator = ζ) {n : ℕ} (β : Braid.BraidGroup n)
    (col : Fin n → J) (hcol : ∀ p, col (Braid.BraidGroup.toPerm n β p) = col p) :
    ∃ x : k,
      IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j)) β col x := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨φ, hφ⟩ := exists_braidHom_weylCrossing hC hg hs hw n
  refine ⟨LinearMap.trace k _ ((φ β).val * PiTensorProduct.map fun p =>
    ColouredBraid.pivot C (fun j => Tilting.WeylModule.action C k ζ (g j)) (col p)), hs, hcol,
    hC, fun w' hw' => ?_⟩
  have hu : IsUnit (ColouredBraid.crossing C s
      (fun j => Tilting.WeylModule.action C k ζ (g j)) w') := by
    rw [crossing_eq_weylCrossing]; exact isUnit_weylCrossing hC hg hs w'
  refine ⟨hu, fun L hL => ?_⟩
  rw [wordOperator_eq (φ := φ) hu (fun i => by
    rw [hφ i, crossing_eq_weylCrossing, weylCrossing_eq_of_isLongestWord hC hg hs hw' hw]) L, hL]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The colouring of a stabilised braid that repeats the last colour is constant on components. -/
theorem snoc_toPerm_stabilisation {α : Type*} {n : ℕ} {β : Braid.BraidGroup (n + 1)}
    {col : Fin (n + 1) → α} (hcol : ∀ p, col (Braid.BraidGroup.toPerm (n + 1) β p) = col p)
    (ε : ℤ) (p : Fin (n + 1 + 1)) :
    Fin.snoc (α := fun _ => α) col (col (Fin.last n))
        (Braid.BraidGroup.toPerm (n + 1 + 1) (Braid.BraidGroup.inclSucc (n + 1) β *
          Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ ε) p) =
      Fin.snoc (α := fun _ => α) col (col (Fin.last n)) p := by
  set c := Fin.snoc (α := fun _ => α) col (col (Fin.last n))
  have hswap : ∀ (m : ℤ) p,
      c ((Braid.BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) ^ m) p) = c p := by
    have h1 : ∀ p, c (Braid.BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) p) = c p := by
      intro p
      refine Equiv.apply_swap_eq_self (v := c) ?_ p
      show c (Fin.last n).castSucc = c (Fin.last (n + 1))
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
    intro m
    induction m using Int.induction_on with
    | zero => intro p; rfl
    | succ m ih => intro p; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h1]
    | pred m ih =>
      intro p
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      exact (h1 _).symm.trans (congrArg c (Equiv.apply_symm_apply _ p))
  rw [map_mul, map_zpow, Braid.BraidGroup.toPerm_σ, Equiv.Perm.mul_apply]
  refine Eq.trans ?_ (hswap ε p)
  generalize (Braid.BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) ^ ε) p = q
  induction q using Fin.lastCases with
  | last => rw [Braid.BraidGroup.toPerm_inclSucc_last]
  | cast i =>
    rw [Braid.BraidGroup.toPerm_inclSucc_castSucc]
    simpa only [c, Fin.snoc_castSucc] using hcol i

/-- A new last strand of the colour of the one before it, with a crossing of sign `e`, multiplies
the quantum trace by `s` to the power of plus or minus `L * (x, x + 2ρ)`. -/
theorem IsBraidQuantumTrace.stabilisation [Module.Free k (∀ j, Tilting.WeylModule C k ζ (g j))]
    [Module.Finite k (∀ j, Tilting.WeylModule C k ζ (g j))] (hC : C.IsFiniteType)
    (hg : ∀ j i, 0 ≤ g j i) (hs : s ^ C.formDenominator = ζ) {n : ℕ}
    {β : Braid.BraidGroup (n + 1)} {col : Fin (n + 1) → J} {x : k}
    (hx : IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j)) β col x)
    (e : ℤˣ) :
    IsBraidQuantumTrace C s (fun j => Tilting.WeylModule.action C k ζ (g j))
      (Braid.BraidGroup.inclSucc (n + 1) β *
        Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ (e : ℤ))
      (Fin.snoc (α := fun _ => J) col (col (Fin.last n)))
      (x * ((s ^ ((e : ℤ) * pairingExponent C (g (col (Fin.last n)))
        (fun i => g (col (Fin.last n)) i + 2)) : kˣ) : k)) := by
  refine ⟨hs, snoc_toPerm_stabilisation hx.2.1 _, hC, fun v hv => ?_⟩
  obtain ⟨ψ', hψ'⟩ := exists_braidHom_weylCrossing hC hg hs hv (n + 1 + 1)
  obtain ⟨ψ, hψ⟩ := exists_braidHom_weylCrossing hC hg hs hv (n + 1)
  rw [← crossing_eq_weylCrossing] at hψ hψ'
  refine ⟨(hx.2.2.2 v hv).1, fun L hL => ?_⟩
  rw [wordOperator_eq (hx.2.2.2 v hv).1 hψ' L, hL, pairingExponent_add_two hC, mul_comm,
    hx.eq_trace hv hψ]
  convert (trace_weylStabilisation hC hg hs hv (fun i => by rw [hψ i, crossing_eq_weylCrossing])
    (fun i => by rw [hψ' i, crossing_eq_weylCrossing]) β col e).symm using 6 <;>
    · unfold ColouredBraid.pivot weylPivot
      congr!

omit [Fintype J] [DecidableEq J] in
/-- The quantum trace in the Weyl modules of a set of weights depends only on the set and on the
weights of the strands. -/
theorem IsBraidQuantumTrace.congr_set {S T : Set (I → ℤ)}
    [Module.Free k (∀ c : S, Tilting.WeylModule C k ζ (c : I → ℤ))]
    [Module.Finite k (∀ c : S, Tilting.WeylModule C k ζ (c : I → ℤ))]
    [Module.Free k (∀ c : T, Tilting.WeylModule C k ζ (c : I → ℤ))]
    [Module.Finite k (∀ c : T, Tilting.WeylModule C k ζ (c : I → ℤ))] (hST : S = T) {n : ℕ}
    {β : Braid.BraidGroup n} {col : Fin n → S} {col' : Fin n → T}
    (hcol : ∀ p, (col p : I → ℤ) = col' p) {x : k}
    (hx : IsBraidQuantumTrace C s (fun c : S => Tilting.WeylModule.action C k ζ c) β col x) :
    IsBraidQuantumTrace C s (fun c : T => Tilting.WeylModule.action C k ζ c) β col' x := by
  subst hST
  rwa [show col' = col from funext fun p => Subtype.ext (hcol p).symm]

end Export

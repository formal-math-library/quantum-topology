import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.CupMap
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The cup product of maps from chains to complexes

A pairing `M ⊗ N → D[n]` of complexes of abelian groups is given by a map from `M` to the complex of
maps from `N` to `D[n]`.  It takes a map from the chains of a simplicial set `X` to `M` and one to
`N` to a map from the chains of `X` to `D[n]`, the cup product: its value on an `n`-simplex is the
sum, over the ways to cut the simplex at a vertex, of the pairings of the value of the first map on
the front face with the value of the second on the back face.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.cupPairing`: the cup product.
* `ComplementaryLemmas.EilenbergMacLane.map_comp_cupPairing`: it is natural in the simplicial set.
* `ComplementaryLemmas.EilenbergMacLane.cupPairing_comp`: it is natural in the two complexes.
-/

open CategoryTheory Simplicial AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {M N M' N' : CochainComplex AddCommGrpCat.{0} ℤ} {D : AddCommGrpCat.{0}} {n : ℕ}
  {X Y : SSet.{0}}

/-! ### Pairings of complexes -/

/-- The family of maps from `N` to `D[n]` that a pairing gives for an element of `M`. -/
def pairingCochain (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (p : ℤ) :
    M.X p →+ CochainComplex.HomComplex.Cochain N (shifted D n) p :=
  (a.f p).hom

/-- The values in `D` of a pairing of complexes `M ⊗ N → D[n]`, which is given as a map `a` to the
complex of maps.  It is zero unless the degrees `p` and `q` add up to `-n`. -/
def pairing (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (p q : ℤ) :
    M.X p →+ N.X q →+ D :=
  if h : q + p = -(n : ℤ) then
    AddMonoidHom.mk' (fun x => ((pairingCochain a p x).v q (-(n : ℤ)) h ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) (-(n : ℤ)) D).hom).hom) fun x x' => by
      rw [map_add]
      exact congrArg AddCommGrpCat.Hom.hom (Preadditive.add_comp _ _ _ _ _ _)
  else 0

theorem pairing_of_eq (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) {p q : ℤ}
    (h : q + p = -(n : ℤ)) (x : M.X p) (y : N.X q) :
    pairing a p q x y = ((pairingCochain a p x).v q (-(n : ℤ)) h ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) (-(n : ℤ)) D).hom) y := by
  rw [pairing, dif_pos h]
  rfl

theorem pairing_of_ne (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) {p q : ℤ}
    (h : q + p ≠ -(n : ℤ)) : pairing a p q = 0 :=
  dif_neg h

/-- A pairing is a map of complexes: up to sign, the boundary moves from one side to the other. -/
theorem pairing_d (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) {p p' q q' : ℤ}
    (hp : p + 1 = p') (hq : q + 1 = q') (x : M.X p) (y : N.X q) :
    pairing a p' q (M.d p p' x) y = p'.negOnePow • pairing a p q' x (N.d q q' y) := by
  by_cases h : q + p' = -(n : ℤ)
  · have h' : q' + p = -(n : ℤ) := by omega
    have hx : pairingCochain a p' (M.d p p' x) =
        CochainComplex.HomComplex.δ p p' (pairingCochain a p x) :=
      (ConcreteCategory.congr_hom (a.comm p p') x).symm
    rw [pairing_of_eq a h, pairing_of_eq a h', hx,
      CochainComplex.HomComplex.δ_v p p' hp _ q _ h _ q' rfl hq, HomologicalComplex.single_obj_d,
      Limits.comp_zero, zero_add, Linear.units_smul_comp, Category.assoc]
    rfl
  · rw [pairing_of_ne a h, pairing_of_ne a (p := p) (q := q') (by omega)]
    simp

/-- The degree of the boundary may be written in any way. -/
theorem pairing_d_left (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) {p p' q : ℤ}
    (hp : p + 1 = p') (x : M.X p) (y : N.X q) :
    pairing a p' q (M.d p p' x) y = pairing a (p + 1) q (M.d p (p + 1) x) y := by
  subst hp
  rfl

/-- The degree of the boundary may be written in any way. -/
theorem pairing_d_right (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) {p q q' : ℤ}
    (hq : q + 1 = q') (x : M.X p) (y : N.X q) :
    pairing a p q' x (N.d q q' y) = pairing a p (q + 1) x (N.d q (q + 1) y) := by
  subst hq
  rfl

/-! ### Values on simplices -/

/-- The value of a map out of the chains of `X` on a simplex. -/
def chainValue {i : ℕ} (t : X _⦋i⦌) : (chains.obj X ⟶ M) →+ M.X (-(i : ℤ)) :=
  AddMonoidHom.mk' (fun x => evalOne _ (simplexChain t ≫ x.f (-(i : ℤ)))) fun x x' => by
    rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, map_add]

theorem chainValue_apply {i : ℕ} (t : X _⦋i⦌) (x : chains.obj X ⟶ M) :
    chainValue t x = evalOne _ (simplexChain t ≫ x.f (-(i : ℤ))) :=
  rfl

/-- The value on the image of a simplex. -/
theorem chainValue_map (h : X ⟶ Y) {i : ℕ} (t : X _⦋i⦌) (x : chains.obj Y ⟶ M) :
    chainValue t (chains.map h ≫ x) = chainValue (h.app _ t) x := by
  rw [chainValue_apply, chainValue_apply, ← simplexChain_map, HomologicalComplex.comp_f,
    Category.assoc]

/-- The value of a composite with a map of complexes. -/
theorem chainValue_comp {i : ℕ} (t : X _⦋i⦌) (x : chains.obj X ⟶ M) (f : M ⟶ M') :
    chainValue t (x ≫ f) = f.f _ (chainValue t x) := by
  rw [chainValue_apply, HomologicalComplex.comp_f, ← Category.assoc]
  rfl

/-- The boundary of the value is the alternating sum of the values on the faces. -/
theorem d_chainValue {i : ℕ} (t : X _⦋i + 1⦌) (x : chains.obj X ⟶ M) :
    M.d (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ)) (chainValue t x) =
      ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) • chainValue (X.δ k t) x := by
  have h : (simplexChain t ≫ x.f (-((i + 1 : ℕ) : ℤ))) ≫ M.d (-((i + 1 : ℕ) : ℤ)) (-(i : ℤ)) =
      ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) • (simplexChain (X.δ k t) ≫ x.f (-(i : ℤ))) := by
    rw [Category.assoc, x.comm, ← Category.assoc, simplexChain_d, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun k _ => Preadditive.zsmul_comp _ _ _
  refine (congrArg (evalOne _) h).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _

/-- The boundary of the value on a vertex vanishes. -/
theorem d_chainValue_zero (t : X _⦋0⦌) (x : chains.obj X ⟶ M) (p : ℤ) :
    M.d (-((0 : ℕ) : ℤ)) p (chainValue t x) = 0 := by
  have h : (simplexChain t ≫ x.f (-((0 : ℕ) : ℤ))) ≫ M.d (-((0 : ℕ) : ℤ)) p = 0 := by
    rw [Category.assoc, x.comm]
    by_cases hp : -((0 : ℕ) : ℤ) + 1 = p
    · have h0 : Limits.IsZero ((chains.obj X).X p) :=
        (X.chainComplex (AddCommGrpCat.of ℤ)).isZero_extend_X ComplexShape.embeddingDownNat p
          fun n hn => by
            rw [ComplexShape.embeddingDownNat_f] at hn
            omega
      rw [h0.eq_of_src (x.f p) 0, Limits.comp_zero, Limits.comp_zero]
    · rw [(chains.obj X).shape _ _ hp, Limits.zero_comp, Limits.comp_zero]
  exact congrArg (evalOne _) h

/-! ### The cup product -/

/-- The value of the cup product of `x` and `y` on an `n`-simplex. -/
def cupValue (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (x : chains.obj X ⟶ M)
    (y : chains.obj X ⟶ N) (s : X _⦋n⦌) : D :=
  ∑ ij ∈ Finset.antidiagonal n, pairing a (-(ij.1 : ℤ)) (-(ij.2 : ℤ))
    (chainValue (X.map (frontFace ij.1 n).op s) x) (chainValue (X.map (backFace ij.2 n).op s) y)

/-- The cup product is a cocycle. -/
theorem sum_cupValue (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (x : chains.obj X ⟶ M)
    (y : chains.obj X ⟶ N) (s : X _⦋n + 1⦌) :
    ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • cupValue a x y (X.δ k s) = 0 := by
  let F (i j : ℕ) : D := pairing a (-(i : ℤ) + 1) (-(j : ℤ))
    (M.d _ _ (chainValue (X.map (frontFace i (n + 1)).op s) x))
    (chainValue (X.map (backFace j (n + 1)).op s) y)
  let G (i j : ℕ) : D := (-1 : ℤ) ^ i • pairing a (-(i : ℤ)) (-(j : ℤ) + 1)
    (chainValue (X.map (frontFace i (n + 1)).op s) x)
    (N.d _ _ (chainValue (X.map (backFace j (n + 1)).op s) y))
  have hFG (i j : ℕ) : F i j + G i j = 0 := by
    have h : (-(i : ℤ) + 1).negOnePow = -(-1) ^ i := by
      rw [Int.negOnePow_succ, Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast]
    simp only [F, G]
    rw [pairing_d a rfl rfl, h, Units.smul_def, ← add_smul]
    simp
  have key (ij : ℕ × ℕ) (h : ij ∈ Finset.antidiagonal n) :
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • pairing a (-(ij.1 : ℤ)) (-(ij.2 : ℤ))
        (chainValue (X.map (frontFace ij.1 n).op (X.δ k s)) x)
        (chainValue (X.map (backFace ij.2 n).op (X.δ k s)) y) =
      F (ij.1 + 1) ij.2 + G ij.1 (ij.2 + 1) := by
    obtain ⟨i, j⟩ := ij
    obtain rfl : i + j = n := Finset.mem_antidiagonal.1 h
    refine (cochainCupAux_leibniz (bilinear (pairing a (-(i : ℤ)) (-(j : ℤ)))) i j
      (fun t => chainValue t x) (fun t => chainValue t y) s).trans ?_
    simp only [← d_chainValue]
    refine congrArg₂ (· + ·) ?_ (congrArg ((-1 : ℤ) ^ i • ·) ?_)
    · exact pairing_d_left a (by push_cast; ring) _ _
    · exact pairing_d_right a (by push_cast; ring) _ _
  have h0 : F 0 (n + 1) = 0 := by
    simp only [F]
    rw [d_chainValue_zero, map_zero, AddMonoidHom.zero_apply]
  have h1 : G (n + 1) 0 = 0 := by
    simp only [G]
    rw [d_chainValue_zero, map_zero, smul_zero]
  simp only [cupValue, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl key, Finset.sum_add_distrib]
  have e0 := Finset.Nat.sum_antidiagonal_succ (n := n) (f := fun ij => F ij.1 ij.2)
  have e1 := Finset.Nat.sum_antidiagonal_succ' (n := n) (f := fun ij => G ij.1 ij.2)
  rw [h0, zero_add] at e0
  rw [h1, zero_add] at e1
  rw [← e0, ← e1, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun ij _ => hFG ij.1 ij.2

/-- The cocycle of a sum. -/
theorem cocycle_add (f g : chains.obj X ⟶ shifted D n) :
    cocycle (f + g) = cocycle f + cocycle g := by
  funext s
  simp only [cocycle, HomologicalComplex.add_f_apply, Preadditive.add_comp, Preadditive.comp_add,
    map_add, Pi.add_apply]

/-- The map of complexes whose cocycle is the cup product. -/
def cupHom (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (x : chains.obj X ⟶ M)
    (y : chains.obj X ⟶ N) : chains.obj X ⟶ shifted D n :=
  (exists_cocycle_eq (cupValue a x y) (sum_cupValue a x y)).choose

theorem cocycle_cupHom (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (x : chains.obj X ⟶ M)
    (y : chains.obj X ⟶ N) : cocycle (cupHom a x y) = cupValue a x y :=
  (exists_cocycle_eq (cupValue a x y) (sum_cupValue a x y)).choose_spec

/-- The **cup product** of two maps out of the chains of `X`, for a pairing `M ⊗ N → D[n]`. -/
def cupPairing (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (X : SSet.{0}) :
    (chains.obj X ⟶ M) →+ (chains.obj X ⟶ N) →+ (chains.obj X ⟶ shifted D n) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (cupHom a x) fun y y' => cocycle_injective <| by
      funext s
      simp only [cocycle_add, cocycle_cupHom, Pi.add_apply, cupValue, map_add,
        Finset.sum_add_distrib]) fun x x' => by
    ext1 y
    refine cocycle_injective ?_
    funext s
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, cocycle_add, cocycle_cupHom,
      Pi.add_apply, cupValue, map_add, Finset.sum_add_distrib]

/-- The cocycle of the cup product. -/
theorem cocycle_cupPairing (a : M ⟶ CochainComplex.HomComplex N (shifted D n))
    (x : chains.obj X ⟶ M) (y : chains.obj X ⟶ N) (s : X _⦋n⦌) :
    cocycle (cupPairing a X x y) s = ∑ ij ∈ Finset.antidiagonal n,
      pairing a (-(ij.1 : ℤ)) (-(ij.2 : ℤ)) (chainValue (X.map (frontFace ij.1 n).op s) x)
        (chainValue (X.map (backFace ij.2 n).op s) y) :=
  congrFun (cocycle_cupHom a x y) s

/-- The cup product is natural in the simplicial set. -/
theorem map_comp_cupPairing (a : M ⟶ CochainComplex.HomComplex N (shifted D n)) (h : X ⟶ Y)
    (x : chains.obj Y ⟶ M) (y : chains.obj Y ⟶ N) :
    chains.map h ≫ cupPairing a Y x y =
      cupPairing a X (chains.map h ≫ x) (chains.map h ≫ y) := by
  refine cocycle_injective ?_
  funext s
  rw [cocycle_comp_left, cocycle_cupPairing, cocycle_cupPairing]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [chainValue_map, chainValue_map]
  exact congrArg₂ (fun t t' => pairing a (-(ij.1 : ℤ)) (-(ij.2 : ℤ)) (chainValue t x)
    (chainValue t' y)) (NatTrans.naturality_apply h (frontFace ij.1 n).op s).symm
    (NatTrans.naturality_apply h (backFace ij.2 n).op s).symm

/-- The cup product is natural in the two complexes: if the pairing `a'` takes `x` and `y` to the
value of `a` on `f x` and `g y`, the same holds for the cup products. -/
theorem cupPairing_comp {a : M ⟶ CochainComplex.HomComplex N (shifted D n)}
    {a' : M' ⟶ CochainComplex.HomComplex N' (shifted D n)} (f : M' ⟶ M) (g : N' ⟶ N)
    (h : ∀ p q x y, pairing a' p q x y = pairing a p q (f.f p x) (g.f q y))
    (x : chains.obj X ⟶ M') (y : chains.obj X ⟶ N') :
    cupPairing a' X x y = cupPairing a X (x ≫ f) (y ≫ g) := by
  refine cocycle_injective ?_
  funext s
  rw [cocycle_cupPairing, cocycle_cupPairing]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [chainValue_comp, chainValue_comp, h]

/-- The hypothesis of `cupPairing_comp`, in terms of cochains: `a' x` is `a (f x)` after `g`. -/
theorem pairing_comp {a : M ⟶ CochainComplex.HomComplex N (shifted D n)}
    {a' : M' ⟶ CochainComplex.HomComplex N' (shifted D n)} {f : M' ⟶ M} {g : N' ⟶ N} {p : ℤ}
    {x : M'.X p} (h : pairingCochain a' p x = (CochainComplex.HomComplex.Cochain.ofHom g).comp
      (pairingCochain a p (f.f p x)) (zero_add p)) {q : ℤ} (y : N'.X q) :
    pairing a' p q x y = pairing a p q (f.f p x) (g.f q y) := by
  by_cases hq : q + p = -(n : ℤ)
  · rw [pairing_of_eq a' hq, pairing_of_eq a hq, h,
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.ofHom_v, Category.assoc]
    rfl
  · rw [pairing_of_ne a' hq, pairing_of_ne a hq]
    simp

end ComplementaryLemmas.EilenbergMacLane

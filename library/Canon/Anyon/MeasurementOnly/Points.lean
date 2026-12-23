import Canon.Anyon.MeasurementOnly.Charge
import Canon.Anyon.MeasurementOnly.ChargeObj
import Canon.Braid.Perm
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Anyons at points on a line and pairwise charge measurements

Charges `x₀, …, x_{N-1}` sit from left to right at points on a line in the disk. The braid group
acts on their fusion spaces by the braiding, permuting the charges, and a braid `g` with an index
`j` gives the pairwise charge measurement along the image under `g` of the small curve around
the points `j`, `j + 1`.

## Main definitions

* `Anyon.braidMor g x y h`: the action of a braid.
* `Anyon.adjacentProj`, `Anyon.curveProj`: the projections of pairwise measurements.
* `Anyon.TotalState X`, `Anyon.totalNormSq`: the space `⊕_c Hom(c, X)` and its squared norm.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Braid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The list with its entries in the places `i`, `i + 1` exchanged. -/
def swapAt : ℕ → List C → List C
  | 0, a :: b :: l => b :: a :: l
  | 0, l => l
  | i + 1, a :: l => a :: swapAt i l
  | _ + 1, [] => []

/-- Exchanging two entries keeps the length of a list. -/
theorem length_swapAt : ∀ (i : ℕ) (l : List C), (swapAt i l).length = l.length
  | 0, _ :: _ :: _ => rfl
  | 0, [] => rfl
  | 0, [_] => rfl
  | i + 1, a :: l => congrArg Nat.succ (length_swapAt i l)
  | _ + 1, [] => rfl

variable [BraidedCategory C]

/-- The counterclockwise exchange of the charges in the places `i`, `i + 1` of a list: the
braiding of these two factors. -/
def crossAt : (i : ℕ) → (l : List C) → (chargeTensor l ≅ chargeTensor (swapAt i l))
  | 0, a :: b :: l =>
    (α_ a b (chargeTensor l)).symm ≪≫ whiskerRightIso (β_ a b) (chargeTensor l) ≪≫
      α_ b a (chargeTensor l)
  | 0, [] => Iso.refl _
  | 0, [_] => Iso.refl _
  | i + 1, a :: l => whiskerLeftIso a (crossAt i l)
  | _ + 1, [] => Iso.refl _

/-- The morphisms from `u` to the products of the lists of `N` charges. -/
def LineHom (u : C) (N : ℕ) : Type (max u v) :=
  Σ l : {l : List C // l.length = N}, (u ⟶ chargeTensor l.1)

/-- Two morphisms into the products of lists with equal lists and equal morphisms are equal. -/
theorem LineHom.ext' {u : C} {N : ℕ} {e e' : LineHom u N} (h : e.1.1 = e'.1.1)
    (hf : e.2 ≫ eqToHom (congrArg chargeTensor h) = e'.2) : e = e' := by
  obtain ⟨⟨l, hl⟩, f⟩ := e
  obtain ⟨⟨l', hl'⟩, f'⟩ := e'
  obtain rfl : l = l' := h
  obtain rfl : f = f' := by simpa using hf
  rfl

/-- Exchanging two places twice gives the list back. -/
theorem swapAt_swapAt : ∀ (i : ℕ) (l : List C), swapAt i (swapAt i l) = l
  | 0, _ :: _ :: _ => rfl
  | 0, [] => rfl
  | 0, [_] => rfl
  | i + 1, a :: l => congrArg (List.cons a) (swapAt_swapAt i l)
  | _ + 1, [] => rfl

/-- The exchange is natural in equalities of lists. -/
theorem eqToHom_crossAt (i : ℕ) {l l' : List C} (h : l = l') :
    (crossAt i l).hom ≫ eqToHom (congrArg (fun m => chargeTensor (swapAt i m)) h) =
      eqToHom (congrArg chargeTensor h) ≫ (crossAt i l').hom := by
  subst h; simp

/-- The counterclockwise exchange of the places `i`, `i + 1`, as a permutation of the morphisms
into the products of lists. -/
def crossPerm (u : C) (N i : ℕ) : Equiv.Perm (LineHom u N) where
  toFun e := ⟨⟨swapAt i e.1.1, (length_swapAt i _).trans e.1.2⟩, e.2 ≫ (crossAt i e.1.1).hom⟩
  invFun e := ⟨⟨swapAt i e.1.1, (length_swapAt i _).trans e.1.2⟩,
    e.2 ≫ eqToHom (congrArg chargeTensor (swapAt_swapAt i e.1.1).symm) ≫
      (crossAt i (swapAt i e.1.1)).inv⟩
  left_inv e := by
    refine LineHom.ext' (swapAt_swapAt i e.1.1) ?_
    have h := eqToHom_crossAt i (swapAt_swapAt i e.1.1).symm
    simp only [Category.assoc]
    rw [reassoc_of% h]
    simp
  right_inv e := by
    refine LineHom.ext' (swapAt_swapAt i e.1.1) ?_
    simp

/-- Exchanges in places at least two apart commute. -/
theorem crossAt_comm : ∀ (i j : ℕ) (_ : i + 2 ≤ j) (l : List C),
    (⟨swapAt i (swapAt j l), (crossAt j l).hom ≫ (crossAt i (swapAt j l)).hom⟩ :
      Σ w : List C, (chargeTensor l ⟶ chargeTensor w)) =
      ⟨swapAt j (swapAt i l), (crossAt i l).hom ≫ (crossAt j (swapAt i l)).hom⟩
  | 0, j + 2, _, a :: b :: w => by
    refine congrArg (Sigma.mk (b :: a :: swapAt j w)) ?_
    change a ◁ (b ◁ (crossAt j w).hom) ≫ ((α_ a b _).inv ≫ (β_ a b).hom ▷ _ ≫ (α_ b a _).hom) =
      ((α_ a b _).inv ≫ (β_ a b).hom ▷ _ ≫ (α_ b a _).hom) ≫ b ◁ (a ◁ (crossAt j w).hom)
    simp only [Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc]
  | 0, j + 2, _, [] => rfl
  | 0, j + 2, _, [a] => by
    refine congrArg (Sigma.mk [a]) ?_
    simp [crossAt, swapAt, chargeTensor]
  | i + 1, j + 1, h, a :: w => by
    have ih := congrArg (fun e : Σ w' : List C, (chargeTensor w ⟶ chargeTensor w') =>
      (⟨a :: e.1, a ◁ e.2⟩ : Σ w' : List C, (chargeTensor (a :: w) ⟶ chargeTensor w')))
      (crossAt_comm i j (by omega) w)
    simp only [whiskerLeft_comp] at ih
    exact ih
  | i + 1, j + 1, _, [] => rfl

/-- The Yang–Baxter equation for the first three factors. -/
theorem crossFirst_yang_baxter (a b c W : C) :
    ((α_ a b (c ⊗ W)).inv ≫ (β_ a b).hom ▷ (c ⊗ W) ≫ (α_ b a (c ⊗ W)).hom) ≫
      b ◁ ((α_ a c W).inv ≫ (β_ a c).hom ▷ W ≫ (α_ c a W).hom) ≫
        ((α_ b c (a ⊗ W)).inv ≫ (β_ b c).hom ▷ (a ⊗ W) ≫ (α_ c b (a ⊗ W)).hom) =
    a ◁ ((α_ b c W).inv ≫ (β_ b c).hom ▷ W ≫ (α_ c b W).hom) ≫
      ((α_ a c (b ⊗ W)).inv ≫ (β_ a c).hom ▷ (b ⊗ W) ≫ (α_ c a (b ⊗ W)).hom) ≫
        c ◁ ((α_ a b W).inv ≫ (β_ a b).hom ▷ W ≫ (α_ b a W).hom) := by
  calc _ = 𝟙 _ ⊗≫ ((α_ a b c).inv ≫ (β_ a b).hom ▷ c ≫ (α_ b a c).hom ≫ b ◁ (β_ a c).hom ≫
          (α_ b c a).inv ≫ (β_ b c).hom ▷ a ≫ (α_ c b a).hom) ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ (β_ b c).hom ≫ (α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫
          (α_ c a b).hom ≫ c ◁ (β_ a b).hom) ▷ W ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.yang_baxter]
    _ = _ := by monoidal

/-- Exchanges in neighbouring places satisfy the braid relation. -/
theorem crossAt_braid : ∀ (i : ℕ) (l : List C), i + 2 < l.length →
    (⟨swapAt i (swapAt (i + 1) (swapAt i l)),
      (crossAt i l).hom ≫ (crossAt (i + 1) (swapAt i l)).hom ≫
        (crossAt i (swapAt (i + 1) (swapAt i l))).hom⟩ :
      Σ w : List C, (chargeTensor l ⟶ chargeTensor w)) =
      ⟨swapAt (i + 1) (swapAt i (swapAt (i + 1) l)),
        (crossAt (i + 1) l).hom ≫ (crossAt i (swapAt (i + 1) l)).hom ≫
          (crossAt (i + 1) (swapAt i (swapAt (i + 1) l))).hom⟩
  | 0, a :: b :: c :: w, _ =>
    congrArg (Sigma.mk (c :: b :: a :: w)) (crossFirst_yang_baxter a b c (chargeTensor w))
  | 0, [_, _], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | 0, [], h => absurd h (by simp)
  | i + 1, [], h => absurd h (by simp)
  | i + 1, a :: w, h => by
    have ih := congrArg (fun e : Σ w' : List C, (chargeTensor w ⟶ chargeTensor w') =>
      (⟨a :: e.1, a ◁ e.2⟩ : Σ w' : List C, (chargeTensor (a :: w) ⟶ chargeTensor w')))
      (crossAt_braid i w (by simp at h; omega))
    simp only [whiskerLeft_comp] at ih
    exact ih

/-- A morphism put before an equality of continuations. -/
theorem LineHom.eq_of_sigma {u : C} {N : ℕ} {l : List C} (f : u ⟶ chargeTensor l)
    {x y : Σ w : List C, (chargeTensor l ⟶ chargeTensor w)} (h : x = y)
    (hx : x.1.length = N) (hy : y.1.length = N) :
    (⟨⟨x.1, hx⟩, f ≫ x.2⟩ : LineHom u N) = ⟨⟨y.1, hy⟩, f ≫ y.2⟩ := by
  subst h; rfl

/-- The action of the braid group on the morphisms into products of `N` charges, generated by
the counterclockwise exchanges. -/
def lineAction (u : C) (N : ℕ) : Braid.BraidGroup N →* Equiv.Perm (LineHom u N) :=
  Braid.BraidGroup.lift (fun i => crossPerm u N i.val)
    (fun i j h => Equiv.ext fun ⟨⟨l, hl⟩, f⟩ => by
      have key := LineHom.eq_of_sigma f (crossAt_comm i.val j.val h l)
        (by simp [length_swapAt, hl]) (by simp [length_swapAt, hl] : _ = N)
      simp only [← Category.assoc] at key
      exact key)
    (fun i j h => Equiv.ext fun ⟨⟨l, hl⟩, f⟩ => by
      have key := LineHom.eq_of_sigma f (crossAt_braid i.val l (by omega))
        (by simp [length_swapAt, hl]) (by simp [length_swapAt, hl] : _ = N)
      simp only [← Category.assoc] at key
      have hj : j.val = i.val + 1 := h.symm
      change crossPerm u N i.val (crossPerm u N j.val (crossPerm u N i.val _)) =
        crossPerm u N j.val (crossPerm u N i.val (crossPerm u N j.val _))
      rw [hj]
      exact key)

/-- The entries of a list after an exchange. -/
theorem getElem?_swapAt : ∀ (i : ℕ) (l : List C), i + 1 < l.length → ∀ k : ℕ,
    (swapAt i l)[k]? = l[Equiv.swap i (i + 1) k]?
  | 0, a :: b :: l, _, k => by
    match k with
    | 0 => simp [swapAt]
    | 1 => simp [swapAt]
    | k + 2 => simp [swapAt, Equiv.swap_apply_def]
  | 0, [_], h, _ => absurd h (by simp)
  | 0, [], h, _ => absurd h (by simp)
  | _ + 1, [], h, _ => absurd h (by simp)
  | i + 1, a :: l, h, k => by
    match k with
    | 0 => simp [swapAt, Equiv.swap_apply_def]
    | k + 1 =>
      rw [show (swapAt (i + 1) (a :: l))[k + 1]? = (swapAt i l)[k]? from rfl,
        getElem?_swapAt i l (by simp at h; omega) k]
      have : Equiv.swap (i + 1) (i + 1 + 1) (k + 1) = Equiv.swap i (i + 1) k + 1 := by
        simp only [Equiv.swap_apply_def, Nat.add_right_cancel_iff]
        split_ifs <;> rfl
      rw [this, List.getElem?_cons_succ]

/-- A braid moves the charge in the place `k` to the place `toPerm N g k`. -/
theorem getElem?_lineAction (u : C) {N : ℕ} (g : Braid.BraidGroup N) (e : LineHom u N)
    (k : Fin N) : (lineAction u N g e).1.1[(Braid.BraidGroup.toPerm N g k).val]? =
      e.1.1[k.val]? := by
  have hg : g ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (N - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing e k with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    unfold lineAction Braid.BraidGroup.toPerm
    rw [Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ]
    have hi : i.val + 1 < e.1.1.length := by have := e.1.2; omega
    change (swapAt i.val e.1.1)[_]? = _
    rw [getElem?_swapAt i.val e.1.1 hi]
    congr 1
    simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [map_mul, Equiv.Perm.mul_apply, map_mul, Equiv.Perm.mul_apply, iha, ihb]
  | inv a _ iha =>
    have h1 := iha ((lineAction u N a)⁻¹ e) ((Braid.BraidGroup.toPerm N a)⁻¹ k)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
    rw [map_inv, map_inv]
    exact h1.symm

/-- The charges in which a braid takes `x`. -/
theorem lineAction_ofFn_fst {N : ℕ} (g : Braid.BraidGroup N) (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i) :
    (lineAction (chargeObj x) N g ⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 (chargeObj x)⟩).1.1 =
      List.ofFn y := by
  refine List.ext_getElem? fun m => ?_
  by_cases hm : m < N
  · obtain ⟨k, hk⟩ := (Braid.BraidGroup.toPerm N g).surjective ⟨m, hm⟩
    have hg := getElem?_lineAction (chargeObj x) g
      ⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 (chargeObj x)⟩ k
    rw [hk] at hg
    simp only at hg
    have hy := h k
    rw [hk] at hy
    rw [hg]
    simp [hm, hy]
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · simp; omega
    · exact (lineAction (chargeObj x) N g _).1.2.trans_le (by omega)

/-- The action `ρ(g)` of a braid `g` on the charges at `N` points, as a morphism from the product
of the charges `x` to that of `y`, for charges that correspond under the permutation of `g`:
the point `i` ends at `toPerm N g i`. It is generated by the braidings of neighbours: no other
family of morphisms multiplies with the braids and has these values (`Anyon.eq_braidMor_iff`).

Convention: the generator `σ j` acts by the braiding of the factors `j`, `j + 1`, read as their counterclockwise exchange; a product of braids acts by its right factor first.

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.5
See more: standard textbooks -/
def braidMor {N : ℕ} (g : Braid.BraidGroup N) (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i) : chargeObj x ⟶ chargeObj y :=
  (lineAction (chargeObj x) N g ⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 (chargeObj x)⟩).2 ≫
    eqToHom (congrArg chargeTensor (lineAction_ofFn_fst g x y h))

end Braid

section Projection

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The projection of the standard pairwise measurement: on a list of charges, the charge
projection on the tensor product of the entries in the places `i`, `i + 1`, tensored with the
identities of the others. For charges `a`, `b` with one fusion channel to `c` it is the projector
`|a, b; c⟩⟨a, b; c|` and the diagram of two trivalent vertices with the factor `√(d_c / (d_a d_b))`
(`Checks.Anyon.adjacentProj_eq_ketbra`, `Checks.Anyon.adjacentProj_eq_vertex`). The projections to
different charges are orthogonal and all of them add up to the identity
(`Checks.adjacentProj_comp_of_ne`, `Anyon.sum_adjacentProj`).

Convention: a list without a place `i + 1`, outside the source's domain, gets `0`.

See more: bfn-measurement-only-topological p.2 -/
noncomputable def adjacentProj (c : SimpleClass C) :
    (i : ℕ) → (l : List C) → (chargeTensor l ⟶ chargeTensor l)
  | 0, a :: b :: l =>
    (α_ a b (chargeTensor l)).inv ≫ chargeProj c (a ⊗ b) ▷ chargeTensor l ≫
      (α_ a b (chargeTensor l)).hom
  | 0, [] => 0
  | 0, [_] => 0
  | i + 1, a :: l => a ◁ adjacentProj c i l
  | _ + 1, [] => 0

/-- A pairwise charge measurement on `N` points: the simple closed curve bounding a disk with two
of the points that a braid `g` makes of the small curve around the points `j`, `j + 1`, given by
the pair `(g, j)`. Every such curve is given by a pair (`Anyon.PairCurve.exists_isCurve`), every
pair gives one (`Anyon.PairCurve.exists_curve`, `Anyon.PairCurve.IsCurve.isJordanCurve`), and two
pairs give isotopic curves exactly when they have one half twist `g σ_j g⁻¹`
(`Anyon.PairCurve.isotopic_iff`).

Convention: a redundant presentation: every curve is given by some pair `(g, j)` and every pair gives one. Pairs of one curve share the half twist `g σ_j g⁻¹` of its disk, and pairs with one half twist have equal projections `curveProj`, so the choice of a pair is harmless.

See more: bfn-measurement-only-topological p.7 -/
def PairCurve (N : ℕ) : Type :=
  Braid.BraidGroup N × Fin (N - 1)

variable [BraidedCategory C]

/-- The projection `Π^γ_c = ρ(g) Π^std_c ρ(g)⁻¹` on the charges `x` of a pairwise charge
measurement with outcome `c` along the curve `γ = (g, j)`: the standard projection of the places
`j`, `j + 1` carried along by the action of the braid `g`.  It depends on the curve alone: every
simple closed curve around two of the points has exactly one projection
(`Anyon.existsUnique_curveProj`).  For each curve the projections of all outcomes make up a
projective measurement: they are self-adjoint, idempotent and add up to the identity
(`Anyon.isMeasurement_curveProj`).

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.2
See more: standard textbooks -/
noncomputable def curveProj {N : ℕ} (c : SimpleClass C) (γ : PairCurve N) (x : Fin N → C) :
    chargeObj x ⟶ chargeObj x :=
  braidMor γ.1⁻¹ x (fun i => x (Braid.BraidGroup.toPerm N γ.1 i))
      (fun i => by simp [map_inv]) ≫
    adjacentProj c γ.2.val (List.ofFn fun i => x (Braid.BraidGroup.toPerm N γ.1 i)) ≫
      braidMor γ.1 (fun i => x (Braid.BraidGroup.toPerm N γ.1 i)) x (fun _ => rfl)

end Projection

section States

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The space of states `⊕_c Hom(c, X)` of anyons making up `X`, with all values `c` of the
total charge. The operations on these states that keep the total charge are exactly the morphisms
(`Anyon.existsUnique_applyTotal`).

Convention: the sum runs over one chosen representative of each isomorphism class of simple objects; there are finitely many.

See more: bfn-measurement-only-topological p.7
See more: standard textbooks -/
abbrev TotalState (X : C) : Type (max u v) :=
  ∀ c : SimpleClass C, c.out ⟶ X

/-- The squared norm on `⊕_c Hom(c, X)` of the standard inner product, the orthogonal sum of
those of the summands. In a fusion category it is the sum of the squared norms of all components, by
`Anyon.totalNormSq_eq_sum`.

Convention: there are finitely many sectors in a fusion category; where infinitely many are non-zero, outside the source's domain, the value is `0` by default.

See more: bfn-measurement-only-topological p.7
See more: standard textbooks -/
noncomputable def totalNormSq {X : C} (Φ : TotalState X) : ℝ :=
  ∑ᶠ c, stateNormSq (Φ c)

/-- The image of a state under a morphism `f : X ⟶ Y`, in every sector of total charge. -/
noncomputable def applyTotal {X Y : C} (f : X ⟶ Y) (Φ : TotalState X) : TotalState Y :=
  fun c => Φ c ≫ f

end States

end Anyon

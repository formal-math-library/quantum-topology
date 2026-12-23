import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumSphere
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Rotation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The element of a point label of a spherical category is balanced and invariant

Both hold for every family of simple objects and both signs: the weight of a tetrahedron is zero
unless the colours of the faces agree on the edges, and a symmetry of the sphere that keeps the
numbers of the sheets fixes every point.

## Main results

* `DefectTQFT.DatumSphere.isBalanced_datumElement`
* `DefectTQFT.DatumSphere.isSphereInvariant_of_marking`
-/

noncomputable section

namespace DefectTQFT.DatumSphere

open CategoryTheory MonoidalCategory Finset

universe u v₁ u₁

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i)) (ψ : Fin N → kˣ) (φ : kˣ)

section Element

/-- The letters `a, …, f` of the six edges, in the rows of the faces opposite to the vertices. -/
def letters : Fin 4 → Fin 3 → Fin 6 :=
  ![![4, 2, 3], ![5, 1, 3], ![5, 0, 4], ![1, 0, 2]]

/-- The letter of an edge. -/
def letterOf (e : ℕ) : Fin 6 :=
  if e = 3 then 0 else if e = 5 then 1 else if e = 6 then 2 else if e = 12 then 3
    else if e = 10 then 4 else 5

theorem letters_table : ∀ i : Fin 4, ∀ e ∈ range 15, IsEdgeOf (oppositeFace i) e →
    ∀ j : Fin 3, (j : ℕ) = edgeSlot (oppositeFace i) e → letters i j = letterOf e := by
  unfold IsEdgeOf; decide +kernel

theorem exists_oppositeFace : ∀ f ∈ faces₃, ∃ i : Fin 4, oppositeFace i = f := by
  unfold faces₃; decide +kernel

theorem oppositeFace_injective : Function.Injective oppositeFace := by
  intro i j h; revert i j; decide +kernel

/-- Where the weight does not vanish the colours of the faces agree on the edges. -/
theorem exists_colour {ε : ℤˣ} {s : Fin 4 → TriangleColour k S}
    (h : sphericalPointWeight S hS ε s ≠ 0) :
    ∃ v : Fin 6 → Fin N, ∀ i j, (s i).edge S j = v (letters i j) := by
  contrapose h
  rw [sphericalPointWeight]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ =>
    sum_eq_zero fun e _ => sum_eq_zero fun f _ => sum_eq_zero fun p _ => sum_eq_zero fun q _ =>
    sum_eq_zero fun r _ => sum_eq_zero fun t _ => if_neg fun hc => h ⟨![a, b, c, d, e, f], ?_⟩
  obtain ⟨h1, h3, h0, h2⟩ := hc
  intro i j
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3] <;>
    fin_cases j <;> rfl

variable {S ψ φ}

open Classical in
/-- The coordinates of the element for the sign `ε`. -/
def datumElement (ε : ℤˣ) (y : PointColouring (datumSphere S ψ φ)) : k :=
  ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS ε s *
    ∏ᶠ q : {q : Fin 4 × LineCell (datumSphere S ψ φ) // q.2.cell = {oppositeFace q.1}},
      if IsEmitting ε q.1.2 then
        (sphericalLine S ψ φ).coord (y q.1.2 : ℕ)
          (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
      else ((sphericalLine S ψ φ).vec (y q.1.2 : ℕ) : TriangleColour k S → k) (s q.1.1)

/-- Coordinates recover a vector of a line label. -/
theorem sum_coord_smul_vec (x : LineMultimodule k) (v : x.carrier) :
    ∑ i : Fin x.rank, x.coord (i : ℕ) v • x.vec (i : ℕ) = v := by
  refine (sum_congr rfl fun i _ => ?_).trans ((Module.finBasis k x.carrier).sum_repr v)
  rw [LineMultimodule.coord, LineMultimodule.vec, dif_pos i.2, dif_pos i.2]
  rfl

/-- Contracting an eigenvector with a sheet. -/
theorem sum_coord_mul_actEntry (x : LineMultimodule k) (s : Fin x.size) (b : ℕ) (m : Fin x.rank)
    (v : x.carrier) (c : k) (hv : x.act s ((x.sheet s).surface.vec b) v = c • v) :
    ∑ i : Fin x.rank, x.coord (i : ℕ) v * x.actEntry s b m i = c * x.coord (m : ℕ) v := by
  rw [← smul_eq_mul c, ← map_smul, ← hv]
  conv_rhs => rw [← sum_coord_smul_vec x v, map_sum, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul]; rfl

/-- Contracting an eigencovector with a sheet. -/
theorem sum_mul_actEntry (x : LineMultimodule k) (s : Fin x.size) (b : ℕ) (m : Fin x.rank)
    (g : x.carrier →ₗ[k] k) (c : k)
    (hg : ∀ v, g (x.act s ((x.sheet s).surface.vec b) v) = c * g v) :
    ∑ i : Fin x.rank, g (x.vec (i : ℕ)) * x.actEntry s b i m = c * g (x.vec (m : ℕ)) := by
  rw [← hg]
  conv_rhs => rw [← sum_coord_smul_vec x (x.act s _ (x.vec (m : ℕ))), map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Contracting with the action of a sheet multiplies with the value at the colour of its side. -/
theorem sum_actEntry {x : LineMultimodule k} (hx : x = sphericalLine S ψ φ) (s : Fin x.size)
    (j : Fin 3)
    (hj : (j : ℕ) = s) (b : ℕ) (m : Fin x.rank) (τ : TriangleColour k S) :
    ∑ i : Fin x.rank, (sphericalLine S ψ φ).coord (i : ℕ)
        (Pi.single τ 1 : TriangleColour k S → k) * x.actEntry s b m i =
      ((sphericalSurface ψ φ).vec b : Fin N → k) (τ.edge S j) *
        (sphericalLine S ψ φ).coord (m : ℕ) (Pi.single τ 1 : TriangleColour k S → k) ∧
    ∑ i : Fin x.rank, ((sphericalLine S ψ φ).vec (i : ℕ) : TriangleColour k S → k) τ *
        x.actEntry s b i m =
      ((sphericalSurface ψ φ).vec b : Fin N → k) (τ.edge S j) *
        ((sphericalLine S ψ φ).vec (m : ℕ) : TriangleColour k S → k) τ := by
  subst hx
  obtain rfl : j = s := Fin.ext hj
  constructor
  · refine sum_coord_mul_actEntry (sphericalLine S ψ φ) j b m
      (Pi.single τ 1 : TriangleColour k S → k)
      (((sphericalSurface ψ φ).vec b : Fin N → k) (τ.edge S j)) ?_
    refine funext fun t => ?_
    change ((sphericalSurface ψ φ).vec b : Fin N → k) (t.edge S j) *
      (Pi.single τ 1 : TriangleColour k S → k) t = _ * (Pi.single τ 1 : TriangleColour k S → k) t
    rcases eq_or_ne t τ with rfl | h
    · rfl
    · simp [h]
  · have g : {g : (sphericalLine S ψ φ).carrier →ₗ[k] k //
        ∀ v : (sphericalLine S ψ φ).carrier, g v = (v : TriangleColour k S → k) τ} :=
      ⟨{ toFun := fun v => (v : TriangleColour k S → k) τ
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
    simp only [← g.2]
    refine sum_mul_actEntry (sphericalLine S ψ φ) j b m g.1
      (((sphericalSurface ψ φ).vec b : Fin N → k) (τ.edge S j)) fun v => ?_
    rw [g.2, g.2]
    rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- A vertex with a surface label is the barycentre of an edge. -/
theorem card_of_label {e : ℕ} {σ : SurfaceLabel k}
    (h : (datumSphere S ψ φ).label {e} = some ⟨2, σ⟩) : (faceVertices e).card = 2 := by
  by_cases h' : IsFaceChain {e}
  swap
  · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h'] at h
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos h', min'_singleton,
    Option.some_inj] at h
  split_ifs at h with h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp)
  · exact h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- An arc has a face among its vertices. -/
theorem exists_face (w : SurfaceCell (datumSphere S ψ φ)) : ∃ g ∈ faces₃, g ∈ w.cell := by
  obtain ⟨cell, label, heq, hcard, rfl⟩ := SurfaceCell.exists_eq_mk w
  by_cases h : IsFaceChain cell
  swap
  · simp [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_neg h] at heq
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos h, Option.some_inj] at heq
  split_ifs at heq with h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)
  · have key : ∀ u ∈ (range 15).powersetCard 2, ∀ hu : IsFaceChain u,
        (faceVertices (u.min' hu.1)).card = 2 → ∃ g ∈ faces₃, g ∈ u := by
      unfold faces₃; decide +kernel
    exact key cell (mem_powersetCard.2 ⟨fun m hm => mem_range.2 (by have := h.2 m hm; omega),
      by omega⟩) h h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) heq) (by simp)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Joined arcs run along one edge. -/
theorem edge_eq_of_surfaceJoined {t t' : SurfaceCell (datumSphere S ψ φ)}
    (h : SurfaceJoined (datumSphere S ψ φ) ∅ t t') : t.cell \ faces₃ = t'.cell \ faces₃ := by
  induction h with
  | refl => rfl
  | @tail y z _ hst ih =>
    obtain ⟨f, σ, -, hy, hz, hc, hf⟩ := hst
    obtain ⟨e, rfl⟩ := card_eq_one.1 (show f.card = 1 by omega)
    have hcase : ∀ w : SurfaceCell (datumSphere S ψ φ), e ∈ w.cell → w.cell \ faces₃ = {e} := by
      intro w hw
      have he : (faceVertices e).card = 2 := card_of_label hf
      obtain ⟨g, hg, hgw⟩ := exists_face w
      have hge : e ≠ g := fun h => by
        have h3 : ∀ f ∈ faces₃, (faceVertices f).card = 3 := by unfold faces₃; decide +kernel
        rw [h, h3 g hg] at he
        omega
      obtain ⟨-, e', -, -, -, hcell⟩ := surfaceCell_eq S ψ φ hg w hgw
      rw [hcell] at hw ⊢
      obtain rfl : e = e' := by simpa [hge] using hw
      have h2 : e ∉ faces₃ := fun h => by
        have h3 : ∀ f ∈ faces₃, (faceVertices f).card = 3 := by unfold faces₃; decide +kernel
        rw [h3 e h] at he
        omega
      ext a
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun h => h.1.resolve_left fun ha => h.2 (ha ▸ hg),
        fun h => ⟨Or.inr h, h ▸ h2⟩⟩
    rw [ih, hcase y (singleton_subset_iff.1 hy), hcase z (singleton_subset_iff.1 hz)]

open Classical in
/-- The element is balanced. -/
theorem isBalanced_datumElement (μ : ∀ p : LineCell (datumSphere S ψ φ), Marking p)
    (hμ : ∀ p t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
      (((μ p).number t : Fin p.label.size) : ℕ) = edgeSlot f e) (ε : ℤˣ) :
    IsBalanced μ ε (datumElement hS ε) := by
  intro p q t t' hj _ b _ y
  have key : ∀ (r : LineCell (datumSphere S ψ φ)) (sh : {t : SurfaceCell _ // r.cell ⊆ t.cell}),
      ∃ (i : Fin 4) (j : Fin 3) (e : ℕ), (sh.1.cell \ faces₃ = {e}) ∧ letters i j = letterOf e ∧
        actAt ε (datumElement hS ε) r ((μ r).number sh) b y =
          ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS ε s *
            (((sphericalSurface ψ φ).vec b : Fin N → k) ((s i).edge S j) *
            ∏ᶠ q : {q : Fin 4 × LineCell (datumSphere S ψ φ) // q.2.cell = {oppositeFace q.1}},
              if IsEmitting ε q.1.2 then
                (sphericalLine S ψ φ).coord (y q.1.2 : ℕ)
                  (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
              else ((sphericalLine S ψ φ).vec (y q.1.2 : ℕ) : TriangleColour k S → k)
                (s q.1.1)) := fun r sh => by
    obtain ⟨hl, f, hf, hr⟩ := lineCell_eq S ψ φ r
    obtain ⟨-, e, he, hne, hE, hcell⟩ := surfaceCell_eq S ψ φ hf sh.1
      (sh.2 (hr ▸ mem_singleton_self f))
    obtain ⟨i₀, rfl⟩ := exists_oppositeFace f hf
    have hnum := hμ r sh (oppositeFace i₀) (by rw [hr]; exact mem_singleton_self _) e
      (by rw [hcell]; simp) hne
    let j : Fin 3 := ⟨edgeSlot (oppositeFace i₀) e, (sheets_table _ hf _ he hE).1⟩
    have hnotmem : e ∉ faces₃ := by
      have h : ∀ f ∈ faces₃, ∀ e ∈ range 15, IsEdgeOf f e → e ∉ faces₃ := by
        unfold IsEdgeOf faces₃; decide +kernel
      exact h _ hf e he hE
    refine ⟨i₀, j, e, ?_, letters_table i₀ e he hE j rfl, ?_⟩
    · ext a
      simp only [hcell, mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun h => h.1.resolve_left fun ha => h.2 (ha ▸ hf),
        fun h => ⟨Or.inr h, h ▸ hnotmem⟩⟩
    let q₀ : {q : Fin 4 × LineCell (datumSphere S ψ φ) // q.2.cell = {oppositeFace q.1}} :=
      ⟨(i₀, r), hr⟩
    have huniq : ∀ q : {q : Fin 4 × LineCell (datumSphere S ψ φ) //
        q.2.cell = {oppositeFace q.1}}, q.1.2 = r → q = q₀ := fun q hq => by
      refine Subtype.ext (Prod.ext (oppositeFace_injective (singleton_injective ?_)) hq)
      rw [← q.2, hq, hr]
    have : Fintype {q : Fin 4 × LineCell (datumSphere S ψ φ) //
        q.2.cell = {oppositeFace q.1}} := Fintype.ofFinite _
    unfold actAt datumElement
    simp only [sum_mul, finprod_eq_prod_of_fintype]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [← mul_prod_erase univ _ (mem_univ q₀), mul_assoc]
    simp only [q₀, Function.update_self]
    have hrest : ∀ x : Fin r.label.rank, ∀ q ∈ univ.erase q₀,
        Function.update y r x q.1.2 = y q.1.2 := fun x q hq =>
      Function.update_of_ne (fun h => (mem_erase.1 hq).1 (huniq q h)) _ _
    rw [← mul_sum]
    congr 1
    obtain ⟨h₁, h₂⟩ := sum_actEntry (S := S) (ψ := ψ) (φ := φ) hl ((μ r).number sh) j hnum.symm b
      (y r) (s i₀)
    have hprod : ∀ x : Fin r.label.rank, (∏ q ∈ univ.erase q₀,
        if IsEmitting ε q.1.2 then (sphericalLine S ψ φ).coord
          (Function.update y r x q.1.2 : ℕ) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
        else ((sphericalLine S ψ φ).vec (Function.update y r x q.1.2 : ℕ) :
          TriangleColour k S → k) (s q.1.1)) = ∏ q ∈ univ.erase q₀,
        if IsEmitting ε q.1.2 then (sphericalLine S ψ φ).coord
          (y q.1.2 : ℕ) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
        else ((sphericalLine S ψ φ).vec (y q.1.2 : ℕ) : TriangleColour k S → k) (s q.1.1) :=
      fun x => prod_congr rfl fun q hq => by rw [hrest x q hq]
    simp only [q₀] at hprod
    simp only [hprod]
    split_ifs with hem
    · rw [← mul_assoc, ← h₁, sum_mul]
      exact sum_congr rfl fun x _ => by ring
    · rw [← mul_assoc, ← h₂, sum_mul]
      exact sum_congr rfl fun x _ => by ring
  obtain ⟨i, j, e, he, hij, hp⟩ := key p t
  obtain ⟨i', j', e', he', hij', hq⟩ := key q t'
  rw [hp, hq]
  have hee : e = e' := singleton_injective (by rw [← he, ← he', edge_eq_of_surfaceJoined hj])
  refine sum_congr rfl fun s _ => ?_
  by_cases hw : sphericalPointWeight S hS ε s = 0
  · simp [hw]
  obtain ⟨v, hv⟩ := exists_colour S hS hw
  rw [hv, hv, hij, hij', hee]

end Element

section Symmetry

open StratifiedComplex

/-- The barycentres of the six edges. -/
def edges₆ : Finset ℕ := {3, 5, 6, 9, 10, 12}

theorem surface_table : ∀ u ∈ (range 15).powersetCard 1 ∪ (range 15).powersetCard 2,
    ∀ hu : IsFaceChain u,
    (faceVertices (u.min' hu.1)).card = 2 → ∃ e ∈ edges₆, e ∈ u ∧ (∀ e' ∈ edges₆, e' ∈ u → e' = e) ∧
      ∀ f ∈ faces₃, f ∈ u → u = {f, e} ∧ IsEdgeOf f e := by
  unfold IsEdgeOf edges₆ faces₃; decide +kernel

theorem ends_table : ∀ e ∈ edges₆, ∀ p ∈ faces₃, ∀ q ∈ faces₃, IsEdgeOf p e → IsEdgeOf q e →
    edgeSlot p e = edgeSlot q e → p = q ∨ p ∈ ([{11, 13}, {7, 11}, {13, 14}] : List (Finset ℕ)).getD
      (edgeSlot p e) ∅ := by
  unfold IsEdgeOf edges₆ faces₃; decide +kernel

variable {S ψ φ}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The rotations that keep the sheets of the line label fix them. -/
theorem rotation_eq {x : LineMultimodule k} (hx : x = sphericalLine S ψ φ) {r : ℕ}
    (hr : x.IsSymmetry r) (i : Fin x.size) : (finRotate x.size ^ r) i = i := by
  subst hx
  change Fin 3 at i
  have h0 : (finRotate 3 ^ r) 0 = 0 := by
    have h : (if (finRotate 3 ^ r) 0 = 0 then (-1 : ℤˣ) else 1) =
        if (0 : Fin 3) = 0 then -1 else 1 := congrArg Sheet.sign (hr (⟨0, Nat.succ_pos 2⟩ : Fin 3))
    by_contra hne
    simp [hne] at h
  have hrot : ∀ n : ℕ, ∀ j : Fin 3, (finRotate 3 ^ n) j = (finRotate 3 ^ n) 0 + j := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro j
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, finRotate_apply,
        finRotate_apply]
      abel
  change (finRotate 3 ^ r) i = i
  rw [hrot, h0, zero_add]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The entries of the rotations are those of the identity. -/
theorem rotationEntry_eq {x : LineMultimodule k} (hx : x = sphericalLine S ψ φ) {r : ℕ}
    (hr : x.IsSymmetry r) (i j : Fin x.rank) :
    x.rotationEntry r (i : ℕ) (j : ℕ) = if i = j then 1 else 0 := by
  subst hx
  rw [LineMultimodule.rotationEntry, dif_pos hr]
  change (sphericalLine S ψ φ).coord (i : ℕ) ((sphericalLine S ψ φ).vec (j : ℕ)) = _
  rw [LineMultimodule.coord, LineMultimodule.vec, dif_pos i.2, dif_pos j.2,
    Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Fin.eta, eq_comm]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The edge of a point on a surface of the sphere. -/
theorem exists_edge (x : (datumSphere S ψ φ).Space)
    (h : ∃ σ, (datumSphere S ψ φ).labelAt x = some ⟨2, σ⟩) :
    ∃ e ∈ edges₆, x.1 e ≠ 0 ∧ (∀ e' ∈ edges₆, x.1 e' ≠ 0 → e' = e) ∧
      ∀ f ∈ faces₃, x.1 f ≠ 0 → (datumSphere S ψ φ).support x.1 = {f, e} ∧ IsEdgeOf f e := by
  obtain ⟨σ, hσ⟩ := h
  change (datumSphere S ψ φ).label ((datumSphere S ψ φ).support x.1) = _ at hσ
  by_cases hu : IsFaceChain ((datumSphere S ψ φ).support x.1)
  swap
  · change tetrahedronLabel _ _ _ ((datumSphere S ψ φ).support x.1) = _ at hσ
    unfold tetrahedronLabel at hσ
    rw [dif_neg hu] at hσ
    exact absurd hσ (Option.some_ne_none _).symm
  change tetrahedronLabel _ _ _ ((datumSphere S ψ φ).support x.1) = _ at hσ
  unfold tetrahedronLabel at hσ
  rw [dif_pos hu, Option.some_inj] at hσ
  split_ifs at hσ with h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) hσ) (by simp)
  · obtain ⟨e, he, heu, huniq, hface⟩ := surface_table _
      (by
        have hsub : (datumSphere S ψ φ).support x.1 ⊆ range 15 := fun m hm => mem_range.2 (by
          have := hu.2 m hm; omega)
        have h4 := hu.card_add_card_le
        have hpos := hu.1.card_pos
        rcases (show ((datumSphere S ψ φ).support x.1).card = 1 ∨
          ((datumSphere S ψ φ).support x.1).card = 2 by omega) with h | h
        · exact mem_union_left _ (mem_powersetCard.2 ⟨hsub, h⟩)
        · exact mem_union_right _ (mem_powersetCard.2 ⟨hsub, h⟩)) hu h2
    exact ⟨e, he, (ne_zero_iff_mem_support x e).2 heu,
      fun e' he' h' => huniq e' he' ((ne_zero_iff_mem_support x e').1 h'),
      fun f hf h' => hface f hf ((ne_zero_iff_mem_support x f).1 h')⟩
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) hσ) (by simp)

/-- The point at the height `t` over `f` on the segment from `f` to `e`. -/
def segmentPoint (f e : ℕ) (t : ℝ) (v : ℕ) : ℝ :=
  if v = f then 1 - t else if v = e then t else 0

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- A symmetry of the sphere sends the two halves of an edge into the halves of one edge. -/
theorem exists_image_edge (Φ : (datumSphere S ψ φ).Iso (datumSphere S ψ φ)) {f f' e : ℕ}
    (hf : f ∈ faces₃) (hf' : f' ∈ faces₃) (hE : IsEdgeOf f e)
    (hΦ : Φ.MapsTo {f} {f'}) :
    ∃ e' ∈ edges₆, IsEdgeOf f' e' ∧ Φ.GermMapsTo f {f, e} {f', e'} ∧
      ∀ x : (datumSphere S ψ φ).Space, (datumSphere S ψ φ).support x.1 = {e} →
        (Φ.toHomeomorph x).1 e' ≠ 0 := by
  have hfacts : ∀ f ∈ faces₃, ∀ e < 15, IsEdgeOf f e → f ≠ e ∧ IsFaceChain {e} ∧
      IsFaceChain {f} ∧ min f e = e ∧ f < 15 := by
    unfold IsEdgeOf faces₃; decide +kernel
  obtain ⟨hne, hce, hcf, hmin, hf15⟩ := hfacts f hf e
    (by have := hE.1.2 e (by simp); omega) hE
  have hfaces : ∀ u, IsFaceChain u → u ∈ (datumSphere S ψ φ).faces := fun u hu => by
    simp [mem_faces, datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hu]
  have hfV : f ∈ (datumSphere S ψ φ).vertexFinset := subset_vertexFinset (hfaces _ hE.1) (by simp)
  have heV : e ∈ (datumSphere S ψ φ).vertexFinset := subset_vertexFinset (hfaces _ hE.1) (by simp)
  have hsupp : ∀ t : ℝ, (datumSphere S ψ φ).support (segmentPoint f e t) =
      (if t = 1 then ∅ else {f}) ∪ (if t = 0 then ∅ else {e}) := fun t => by
    ext v
    simp only [StratifiedComplex.support, mem_filter, mem_union]
    by_cases hv : v = f
    · subst hv
      by_cases ht : t = 1 <;> by_cases ht' : t = 0 <;>
        simp_all [segmentPoint, eq_comm]
      exact fun h => ht (by linarith)
    · by_cases hv' : v = e
      · subst hv'
        by_cases ht : t = 1 <;> by_cases ht' : t = 0 <;> simp_all [segmentPoint]
      · by_cases ht : t = 1 <;> by_cases ht' : t = 0 <;> simp_all [segmentPoint]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, segmentPoint f e t ∈
      (datumSphere S ψ φ).points := fun t ht => by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
    · unfold segmentPoint
      split_ifs <;> linarith [ht.1, ht.2]
    · rw [segmentPoint, if_neg fun h => hv (by rw [h]; exact hfV),
        if_neg fun h => hv (by rw [h]; exact heV)]
    · rw [hsupp]
      by_cases h1 : t = 1
      · simpa [h1] using hfaces _ hce
      by_cases h0 : t = 0
      · simpa [h0] using hfaces _ hcf
      simpa [h1, h0] using hfaces _ hE.1
    · rw [← sum_subset (s₁ := {f, e}) (insert_subset_iff.2 ⟨hfV, singleton_subset_iff.2 heV⟩)]
      · rw [sum_pair hne]
        simp [segmentPoint, hne.symm]
      · intro v _ hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        rw [segmentPoint, if_neg hv.1, if_neg hv.2]
  let seg : Set.Icc (0 : ℝ) 1 → (datumSphere S ψ φ).Space := fun t =>
    ⟨segmentPoint f e t, hmem t t.2⟩
  have hseg : Continuous seg := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    unfold segmentPoint
    split_ifs <;> fun_prop
  have hlab : ∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ≠ 0 →
      ∃ σ, (datumSphere S ψ φ).labelAt (Φ.toHomeomorph (seg t)) = some ⟨2, σ⟩ := fun t ht => by
    refine ⟨sphericalSurface ψ φ, ?_⟩
    rw [Φ.labelAt_eq]
    change (datumSphere S ψ φ).label ((datumSphere S ψ φ).support (segmentPoint f e t)) = _
    rw [hsupp, if_neg ht]
    by_cases h1 : (t : ℝ) = 1
    · simp [h1, datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hce, hE.2]
    · simp [h1, datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hE.1,
        min'_insert, hmin, hE.2]
  let D := {t : Set.Icc (0 : ℝ) 1 // (t : ℝ) ≠ 0}
  let z : D → (datumSphere S ψ φ).Space := fun t => Φ.toHomeomorph (seg t.1)
  have hz : Continuous z := Φ.toHomeomorph.continuous.comp (hseg.comp continuous_subtype_val)
  choose E hE6 hEne hEuniq hEface using fun t : D => exists_edge (z t) (hlab t.1 t.2)
  have hloc : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq E).2 fun t => by
    have hc : Continuous fun u : D => (z u).1 (E t) :=
      (continuous_apply (E t)).comp (continuous_subtype_val.comp hz)
    filter_upwards [hc.continuousAt.eventually_ne (hEne t)] with u hu
    exact (hEuniq u (E t) (hE6 t) hu).symm
  have : PreconnectedSpace D := by
    have hpc : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Ioc
    let g : Set.Ioc (0 : ℝ) 1 → D := fun a => ⟨⟨a.1, a.2.1.le, a.2.2⟩, a.2.1.ne'⟩
    refine DenseRange.preconnectedSpace (f := g) (Function.Surjective.denseRange fun t => ?_)
      (by fun_prop)
    exact ⟨⟨t.1.1, lt_of_le_of_ne t.1.2.1 (Ne.symm t.2), t.1.2.2⟩, rfl⟩
  have hconst : ∀ t u, E t = E u := fun t u => hloc.apply_eq_of_preconnectedSpace t u
  let zero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hz0 : (Φ.toHomeomorph (seg zero)).1 f' ≠ 0 := by
    refine (ne_zero_iff_mem_support _ f').2 ?_
    rw [hΦ (seg zero) (by simp [seg, zero, hsupp])]
    exact mem_singleton_self f'
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (((continuous_apply f').comp (continuous_subtype_val.comp
      (Φ.toHomeomorph.continuous.comp hseg))).continuousAt.eventually_ne hz0)
  let one : D := ⟨⟨1, zero_le_one, le_rfl⟩, one_ne_zero⟩
  have hnear' : ∀ t : D, (t.1 : ℝ) < δ →
      (datumSphere S ψ φ).support (z t).1 = {f', E one} ∧ IsEdgeOf f' (E one) := fun t ht => by
    rw [hconst one t]
    refine hEface t f' hf' (hnear ?_)
    change dist ((t.1 : Set.Icc (0 : ℝ) 1) : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.1.2.1]
    exact ht
  refine ⟨E one, hE6 one, ?_, ⟨min δ 1, lt_min hδ one_pos, fun x hx hxf => ?_⟩, fun x hx => ?_⟩
  · exact (hnear' ⟨⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩,
      (lt_min (half_pos hδ) one_pos).ne'⟩ ((min_le_left _ _).trans_lt (half_lt_self hδ))).2
  · have hxe : x.1 e ≠ 0 := (ne_zero_iff_mem_support x e).2 (by rw [hx]; simp)
    have hsum : x.1 f + x.1 e = 1 := by
      rw [← x.2.2.2.2, ← sum_subset (s₁ := {f, e})
        (insert_subset_iff.2 ⟨hfV, singleton_subset_iff.2 heV⟩), sum_pair hne]
      exact fun v _ hv => eq_zero_of_support_subset x hx.subset hv
    have hx_eq : x = seg ⟨x.1 e, x.2.1 e, by linarith [x.2.1 f]⟩ := by
      refine Subtype.ext (funext fun v => ?_)
      change x.1 v = segmentPoint f e (x.1 e) v
      unfold segmentPoint
      split_ifs with h1 h2
      · subst h1; linarith
      · rw [h2]
      · exact eq_zero_of_support_subset x hx.subset (by simp [h1, h2])
    rw [hx_eq]
    exact (hnear' ⟨_, hxe⟩ (by linarith [min_le_left δ 1])).1
  · have hx_eq : x = seg one.1 := by
      refine Subtype.ext ((eq_single_of_support_subset_singleton x hx.subset).trans
        (funext fun v => ?_))
      change (Pi.single e (1 : ℝ) : ℕ → ℝ) v = segmentPoint f e 1 v
      rcases eq_or_ne v e with rfl | hv
      · simp [segmentPoint, hne.symm]
      · simp [segmentPoint, hv]
    rw [hx_eq]
    exact hEne one

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Every face is a point of the sphere. -/
theorem exists_lineCell {f : ℕ} (hf : f ∈ faces₃) :
    ∃ p : LineCell (datumSphere S ψ φ), p.cell = {f} := by
  have h : ∀ f ∈ faces₃, IsFaceChain {f} ∧ (faceVertices f).card = 3 := by
    unfold faces₃; decide +kernel
  refine ⟨LineCell.mk {f} (sphericalLine S ψ φ) ?_ (by simp), rfl⟩
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos (h f hf).1,
    min'_singleton, (h f hf).2]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- An edge of a face is an arc of the sphere. -/
theorem exists_surfaceCell {a b : ℕ} (ha : a ∈ faces₃) (hab : IsEdgeOf a b) :
    ∃ t : SurfaceCell (datumSphere S ψ φ), t.cell = {a, b} := by
  have key : ∀ g ∈ faces₃, ∀ e < 15, IsEdgeOf g e → min g e = e ∧ g ≠ e := by
    unfold IsEdgeOf faces₃; decide +kernel
  obtain ⟨hmin, hne⟩ := key a ha b (by have := hab.1.2 b (by simp); omega) hab
  have hm : ({a, b} : Finset ℕ).min' hab.1.1 = b := by simpa [min'_insert] using hmin
  refine ⟨SurfaceCell.mk {a, b} (sphericalSurface ψ φ) ?_ (by simp [card_pair hne]), rfl⟩
  simp only [datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hab.1, hm, hab.2]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The image of an edge at a point has the slot of the edge. -/
theorem exists_slot_eq {μ : ∀ p : LineCell (datumSphere S ψ φ), Marking p}
    (hμ : ∀ p t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
      (((μ p).number t : Fin p.label.size) : ℕ) = edgeSlot f e)
    (Φ : (datumSphere S ψ φ).Iso (datumSphere S ψ φ)) {p p' : LineCell (datumSphere S ψ φ)}
    {r : ℕ} (hmaps : Φ.MapsTo p.cell p'.cell) (hr : p.label.IsSymmetry r)
    (hgerm : ∀ (t : {t : SurfaceCell (datumSphere S ψ φ) // p.cell ⊆ t.cell})
      (t' : {t : SurfaceCell (datumSphere S ψ φ) // p'.cell ⊆ t.cell}),
      (∃ u, p.cell = {u} ∧ Φ.GermMapsTo u t.1.cell t'.1.cell) →
        ((μ p').number t' : ℕ) = ((finRotate _ ^ r) ((μ p).number t) : ℕ))
    {f f' e : ℕ} (hp : p.cell = {f}) (hp' : p'.cell = {f'}) (hfe : IsEdgeOf f e) :
    ∃ e' ∈ edges₆, IsEdgeOf f' e' ∧ edgeSlot f' e' = edgeSlot f e ∧
      ∀ z : (datumSphere S ψ φ).Space, (datumSphere S ψ φ).support z.1 = {e} →
        (Φ.toHomeomorph z).1 e' ≠ 0 := by
  obtain ⟨hl, g, hg, hpg⟩ := lineCell_eq S ψ φ p
  obtain rfl := singleton_injective (hp.symm.trans hpg)
  obtain ⟨-, g', hg', hpg'⟩ := lineCell_eq S ψ φ p'
  obtain rfl := singleton_injective (hp'.symm.trans hpg')
  obtain ⟨e', he', hE', hgm, hz⟩ := exists_image_edge Φ hg hg' hfe
    (hp ▸ hp' ▸ hmaps)
  refine ⟨e', he', hE', ?_, hz⟩
  obtain ⟨t, ht⟩ := exists_surfaceCell (S := S) (ψ := ψ) (φ := φ) hg hfe
  obtain ⟨t', ht'⟩ := exists_surfaceCell (S := S) (ψ := ψ) (φ := φ) hg' hE'
  have hne : ∀ {a b}, IsEdgeOf a b → a ∈ faces₃ → b ≠ a := fun {a b} h ha hab => by
    have h3 : ∀ f ∈ faces₃, (faceVertices f).card = 3 := by unfold faces₃; decide +kernel
    have := h.2
    rw [hab, h3 a ha] at this
    omega
  have hn := hgerm ⟨t, by rw [hp, ht]; simp⟩ ⟨t', by rw [hp', ht']; simp⟩
    ⟨f, hp, by rw [ht, ht']; exact hgm⟩
  rw [rotation_eq hl hr, hμ p' ⟨t', _⟩ f' (by rw [hp']; simp) e' (by rw [ht']; simp)
    (hne hE' hg'), hμ p ⟨t, _⟩ f (by rw [hp]; simp) e (by rw [ht]; simp) (hne hfe hg)] at hn
  exact hn

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- A symmetry that keeps the numbers of the sheets fixes the points. -/
theorem map_eq_self {μ : ∀ p : LineCell (datumSphere S ψ φ), Marking p}
    (hμ : ∀ p t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
      (((μ p).number t : Fin p.label.size) : ℕ) = edgeSlot f e)
    (Φ : (datumSphere S ψ φ).Iso (datumSphere S ψ φ))
    (π : LineCell (datumSphere S ψ φ) ≃ LineCell (datumSphere S ψ φ))
    (r : LineCell (datumSphere S ψ φ) → ℕ) (hmaps : ∀ p, Φ.MapsTo p.cell (π p).cell)
    (hr : ∀ p : LineCell (datumSphere S ψ φ), p.label.IsSymmetry (r p))
    (hgerm : ∀ (p : LineCell (datumSphere S ψ φ))
      (t : {t : SurfaceCell (datumSphere S ψ φ) // p.cell ⊆ t.cell})
      (t' : {t : SurfaceCell (datumSphere S ψ φ) // (π p).cell ⊆ t.cell}),
      (∃ u, p.cell = {u} ∧ Φ.GermMapsTo u t.1.cell t'.1.cell) →
        ((μ (π p)).number t' : ℕ) = ((finRotate _ ^ r p) ((μ p).number t) : ℕ))
    (p : LineCell (datumSphere S ψ φ)) : π p = p := by
  have step : ∀ p q : LineCell (datumSphere S ψ φ), ∀ f g e, p.cell = {f} → q.cell = {g} →
      IsEdgeOf f e → IsEdgeOf g e → ∀ f' g', (π p).cell = {f'} → (π q).cell = {g'} →
      ∃ e' ∈ edges₆, IsEdgeOf f' e' ∧ IsEdgeOf g' e' ∧ edgeSlot f' e' = edgeSlot f e ∧
        edgeSlot g' e' = edgeSlot g e := by
    intro p q f g e hp hq hfe hge f' g' hp' hq'
    obtain ⟨e₁, he₁, hE₁, hs₁, hz₁⟩ := exists_slot_eq hμ Φ (hmaps p) (hr p) (hgerm p) hp hp' hfe
    obtain ⟨e₂, -, hE₂, hs₂, hz₂⟩ := exists_slot_eq hμ Φ (hmaps q) (hr q) (hgerm q) hq hq' hge
    have heq : e₁ = e₂ := by
      obtain ⟨z, hz⟩ := exists_support_eq (P := datumSphere S ψ φ) (s := {e}) (by
        have : ∀ u, IsFaceChain u → u ∈ (datumSphere S ψ φ).faces := fun u hu => by
          simp [mem_faces, datumSphere, tetrahedronSphere, tetrahedronLabel, dif_pos hu]
        exact this _ ⟨singleton_nonempty e, fun m hm => by
          rw [mem_singleton] at hm
          subst hm
          obtain ⟨h1, h2, -⟩ := hfe.1.2 m (by simp)
          exact ⟨h1, h2, fun m' hm' _ => by rw [mem_singleton.1 hm']⟩⟩)
      obtain ⟨e₀, -, -, huniq, -⟩ := exists_edge (Φ.toHomeomorph z) ⟨sphericalSurface ψ φ, by
        rw [Φ.labelAt_eq]
        change (datumSphere S ψ φ).label _ = _
        rw [hz]
        simp [datumSphere, tetrahedronSphere, tetrahedronLabel, IsFaceChain, hfe.2]
        exact ⟨(hfe.1.2 e (by simp)).1, (hfe.1.2 e (by simp)).2.1⟩⟩
      have he₂ : e₂ ∈ edges₆ := by
        have h : ∀ a ∈ faces₃, ∀ b < 15, IsEdgeOf a b → b ∈ edges₆ := by
          unfold IsEdgeOf faces₃ edges₆; decide +kernel
        obtain ⟨-, g₀, hg₀, hqg⟩ := lineCell_eq S ψ φ (π q)
        obtain rfl := singleton_injective (hq'.symm.trans hqg)
        exact h _ hg₀ e₂ (by have := hE₂.1.2 e₂ (by simp); omega) hE₂
      rw [huniq e₁ he₁ (hz₁ z hz), huniq e₂ he₂ (hz₂ z hz)]
    exact ⟨e₁, he₁, hE₁, heq ▸ hE₂, hs₁, heq ▸ hs₂⟩
  choose q hq using fun f (hf : f ∈ faces₃) => exists_lineCell (S := S) (ψ := ψ) (φ := φ) hf
  let P7 := q 7 (by decide)
  let P11 := q 11 (by decide)
  let P13 := q 13 (by decide)
  let P14 := q 14 (by decide)
  have himg : ∀ p : LineCell (datumSphere S ψ φ), ∃ f ∈ faces₃, (π p).cell = {f} := fun p =>
    (lineCell_eq S ψ φ (π p)).2
  obtain ⟨a, ha, ha'⟩ := himg P7
  obtain ⟨b, hb, hb'⟩ := himg P11
  obtain ⟨c, hc, hc'⟩ := himg P13
  obtain ⟨d, hd, hd'⟩ := himg P14
  have hdist : ∀ (u v : LineCell (datumSphere S ψ φ)) (i j : ℕ), u.cell = {i} → v.cell = {j} →
      i ≠ j → ∀ i' j', (π u).cell = {i'} → (π v).cell = {j'} → i' ≠ j' :=
    fun u v i j hu hv hij i' j' hu' hv' h => hij (singleton_injective (by
      rw [← hu, ← hv, π.injective (LineCell.ext_cell (hu'.trans (h ▸ hv'.symm)))]))
  have edge : IsEdgeOf 11 9 ∧ IsEdgeOf 13 9 ∧ IsEdgeOf 7 3 ∧ IsEdgeOf 11 3 ∧ IsEdgeOf 13 12 ∧
      IsEdgeOf 14 12 ∧ edgeSlot 11 9 = 0 ∧ edgeSlot 13 9 = 0 ∧ edgeSlot 7 3 = 1 ∧
      edgeSlot 11 3 = 1 ∧ edgeSlot 13 12 = 2 ∧ edgeSlot 14 12 = 2 := by
    unfold IsEdgeOf; decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, s1, s2, s3, s4, s5, s6⟩ := edge
  obtain ⟨u, hu, hub, huc, sub, suc⟩ := step P11 P13 11 13 9 (hq _ _) (hq _ _) h1 h2 b c hb' hc'
  obtain ⟨v, hv, hva, hvb, sva, svb⟩ := step P7 P11 7 11 3 (hq _ _) (hq _ _) h3 h4 a b ha' hb'
  obtain ⟨w, hw, hwc, hwd, swc, swd⟩ := step P13 P14 13 14 12 (hq _ _) (hq _ _) h5 h6 c d hc' hd'
  have nbc := hdist P11 P13 11 13 (hq _ _) (hq _ _) (by decide) b c hb' hc'
  have nab := hdist P7 P11 7 11 (hq _ _) (hq _ _) (by decide) a b ha' hb'
  have ncd := hdist P13 P14 13 14 (hq _ _) (hq _ _) (by decide) c d hc' hd'
  have tb := (ends_table u hu b hb c hc hub huc (by omega)).resolve_left nbc
  have tc := (ends_table u hu c hc b hb huc hub (by omega)).resolve_left nbc.symm
  have tb' := (ends_table v hv b hb a ha hvb hva (by omega)).resolve_left nab.symm
  have ta := (ends_table v hv a ha b hb hva hvb (by omega)).resolve_left nab
  have td := (ends_table w hw d hd c hc hwd hwc (by omega)).resolve_left ncd.symm
  have tc' := (ends_table w hw c hc d hd hwc hwd (by omega)).resolve_left ncd
  rw [sub, s1] at tb
  rw [suc, s2] at tc
  rw [svb, s4] at tb'
  rw [sva, s3] at ta
  rw [swd, s6] at td
  rw [swc, s5] at tc'
  simp only [List.getD_cons_zero, List.getD_cons_succ, mem_insert, mem_singleton]
    at tb tc tb' ta td tc'
  have hb11 : b = 11 := by omega
  have hc13 : c = 13 := by omega
  have ha7 : a = 7 := by omega
  have hd14 : d = 14 := by omega
  have hπ : ∀ p, π p = p := fun p => by
    obtain ⟨-, f, hf, hpf⟩ := lineCell_eq S ψ φ p
    have : p = q f hf := LineCell.ext_cell (hpf.trans (hq f hf).symm)
    refine LineCell.ext_cell ?_
    rw [hpf, this]
    simp only [faces₃, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ha'.trans (congrArg _ ha7)
    · exact hb'.trans (congrArg _ hb11)
    · exact hc'.trans (congrArg _ hc13)
    · exact hd'.trans (congrArg _ hd14)
  exact hπ p

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- In either direction the entries of a rotation are those of the identity. -/
theorem ite_rotationEntry {x : LineMultimodule k} (hx : x = sphericalLine S ψ φ) {r r' : ℕ}
    (hr : x.IsSymmetry r) (hr' : x.IsSymmetry r') (c : Prop) [Decidable c] (i j : Fin x.rank) :
    (if c then x.rotationEntry r (i : ℕ) (j : ℕ) else x.rotationEntry r' (j : ℕ) (i : ℕ)) =
      if i = j then 1 else 0 := by
  rw [rotationEntry_eq hx hr i j, rotationEntry_eq hx hr' j i]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Every tensor is invariant. -/
theorem isSphereInvariant_of_marking (μ : ∀ p : LineCell (datumSphere S ψ φ), Marking p)
    (hμ : ∀ p t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
      (((μ p).number t : Fin p.label.size) : ℕ) = edgeSlot f e) (ε : ℤˣ)
    (F : PointColouring (datumSphere S ψ φ) → k) : IsSphereInvariant μ ε F := by
  intro Φ π r hmaps hr hgerm x
  have hπ := map_eq_self hμ Φ π r hmaps hr hgerm
  classical
  have hx : ∀ p, (x (π p) : ℕ) = (x p : ℕ) := fun p => congrArg (fun q => (x q : ℕ)) (hπ p)
  have key : ∀ (y : PointColouring (datumSphere S ψ φ)) (p : LineCell (datumSphere S ψ φ)),
      (if IsEmitting ε p then p.label.rotationEntry (r p) (x (π p) : ℕ) (y p : ℕ)
        else p.label.rotationEntry ((p.label.size - 1) * r p) (y p : ℕ) (x (π p) : ℕ)) =
        if x p = y p then 1 else 0 := fun y p => by
    rw [hx p]
    exact ite_rotationEntry (lineCell_eq S ψ φ p).1 (hr p) ((hr p).mul_left _) _ _ _
  refine Eq.symm ((finsum_congr fun y => congrArg (F y * ·) (finprod_congr (key y))).trans ?_)
  refine (finsum_eq_single _ x fun y hy => ?_).trans ?_
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
    change F y * _ = 0
    rw [finprod_eq_zero _ p (if_neg (fun h => hp h.symm)) (Set.toFinite _), mul_zero]
  · simp

end Symmetry

end DefectTQFT.DatumSphere

end

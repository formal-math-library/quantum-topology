import Canon.Bridge.Proofs.Stellar.Refinement
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize

/-!
# Piecewise-linearly homeomorphic complexes are joined by starrings of edges

A piecewise-linear homeomorphism of finite complexes is linear on the cells of finitely many
linear functionals, and so is its inverse. The cells of both families, carried to either side,
form posets that are isomorphic, and on each side the complex of chains of cells is linked to the
complex itself. So the two complexes have a common subdivision up to renaming, on each simplex of
which the homeomorphism is linear.

## Main definitions

* `Canon.Stellar.Label`: vertex names with a carrier.
* `Canon.Stellar.labelledFaces`: the faces of a complex in these names.

## Main results

* `Canon.Stellar.exists_common_subdivision`: the common subdivision of a piecewise-linear
  homeomorphism.
-/

open Set

namespace Canon.Stellar

variable {V W : Type*}

/-- Vertex names with a non-empty carrier, infinitely many for each carrier. -/
abbrev Label (V : Type*) := {s : Finset V // s.Nonempty} × ℕ

/-- The carrier of a name. -/
def carrier (x : Label V) : Finset V := x.1.1

/-- The name of a vertex of the base. -/
def baseLabel (v : V) : Label V := (⟨{v}, Finset.singleton_nonempty v⟩, 0)

/-- Every carrier has infinitely many names. -/
theorem infinite_carrier_eq (τ : Finset V) (hτ : τ.Nonempty) :
    {x : Label V | carrier x = τ}.Infinite :=
  infinite_of_injective_forall_mem (f := fun n : ℕ => ((⟨τ, hτ⟩, n) : Label V))
    (fun _ _ h => congrArg Prod.snd h) fun _ => rfl

/-- Carriers are non-empty. -/
theorem carrier_nonempty (x : Label V) : (carrier x).Nonempty := x.1.2

/-- The carrier of the name of a base vertex. -/
theorem carrier_baseLabel (v : V) : carrier (baseLabel v) = {v} := rfl

instance [Nonempty V] : Infinite (Label V) :=
  Infinite.of_injective (fun n : ℕ =>
    (((⟨{Classical.arbitrary V}, Finset.singleton_nonempty _⟩ : {s : Finset V // s.Nonempty}), n) :
      Label V)) fun _ _ h => congrArg Prod.snd h

/-- Base vertices have different names. -/
theorem baseLabel_injective : Function.Injective (baseLabel (V := V)) := fun _ _ h =>
  Finset.singleton_injective (congrArg carrier h)

section Faces

variable [DecidableEq V]

/-- The faces of a complex, with the empty set, in the names of their vertices. -/
def labelledFaces (K : AbstractSimplicialComplex V) : Set (Finset (Label V)) :=
  Finset.image baseLabel '' baseFaces K

variable [Fintype V] [Nonempty V] {K : AbstractSimplicialComplex V} {n : ℕ}

omit [Nonempty V] [DecidableEq V] in
/-- The signs of the coordinates of a point of a cone are determined by its support. -/
theorem sign_coord_eq {K : Set (Finset V)} {F : Fin 0 → (V → ℝ) → ℝ} {x y : V → ℝ}
    (hx : x ∈ coneOn K) (hy : y ∈ coneOn K) :
    IsFace (signs F x) (signs F y) ↔ cellSupport (signs F x) ⊆ cellSupport (signs F y) := by
  refine ⟨cellSupport_mono, fun h => ?_⟩
  rintro (v | k)
  · rcases eq_or_ne (x v) 0 with h0 | h0
    · exact Or.inl (by rw [signs_inl, h0, sign_zero])
    · have hy0 := mem_cellSupport.1 (h (mem_cellSupport.2 h0))
      exact Or.inr (by rw [signs_inl, signs_inl, sign_pos ((hx.1 v).lt_of_ne' h0),
        sign_pos ((hy.1 v).lt_of_ne' hy0)])
  · exact k.elim0

/-- A complex is linked to the complex of chains of the cells cut out by linear functionals. -/
theorem linked_chains_cells_linear (φ : Fin n → (V → ℝ) →ₗ[ℝ] ℝ)
    {f : (V ⊕ Fin 0 ⊕ Fin n → SignType) → Label V}
    (hf : InjOn f (cells (baseFaces K)
      (Sum.elim (Fin.elim0 : Fin 0 → (V → ℝ) → ℝ) fun i x => φ i x)))
    (hcf : ∀ c ∈ cells (baseFaces K)
      (Sum.elim (Fin.elim0 : Fin 0 → (V → ℝ) → ℝ) fun i x => φ i x),
        carrier (f c) = cellSupport c) :
    Linked carrier (baseFaces K) (labelledFaces K) (chains CellComparable f (cells (baseFaces K)
      (Sum.elim (Fin.elim0 : Fin 0 → (V → ℝ) → ℝ) fun i x => φ i x))) := by
  classical
  set F₀ : Fin 0 → (V → ℝ) → ℝ := Fin.elim0
  have hF₀ : IsPiecewiseLinearFamily (baseFaces K) F₀ := by
    convert isPiecewiseLinearFamily_of_linear (K := baseFaces K)
      (Fin.elim0 : Fin 0 → (V → ℝ) →ₗ[ℝ] ℝ) using 2
  have hK := isLowerSet_baseFaces K
  obtain ⟨f₀, hf₀, hcf₀⟩ := exists_naming (car := carrier)
    (Set.toFinite {τ ∈ baseFaces K | τ.Nonempty}) id (fun τ hτ => hτ.2) infinite_carrier_eq
  have hinj : InjOn cellSupport (cells (baseFaces K) F₀) := by
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ _ ⟨y, ⟨hy, -⟩, rfl⟩ h
    exact ((sign_coord_eq hx hy).2 h.subset).antisymm ((sign_coord_eq hy hx).2 h.symm.subset)
  have himage : cellSupport '' cells (baseFaces K) F₀ = {τ ∈ baseFaces K | τ.Nonempty} := by
    refine Subset.antisymm ?_ fun τ hτ => ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨cellSupport_mem hK hc, cellSupport_nonempty hc⟩
    · obtain ⟨v, hv⟩ := hτ.2
      refine ⟨signs F₀ fun w => if w ∈ τ then 1 else 0, ⟨_, ⟨⟨fun w => ?_, τ, hτ.1, fun w hw =>
        ?_⟩, fun h => ?_⟩, rfl⟩, ?_⟩
      · split <;> norm_num
      · by_contra h
        simp [h] at hw
      · simpa [hv] using congrFun (mem_singleton_iff.1 h) v
      · ext w
        rw [mem_cellSupport]
        by_cases h : w ∈ τ <;> simp [h]
  have hcar₀ : ∀ c ∈ cells (baseFaces K) F₀, carrier ((f₀ ∘ cellSupport) c) = cellSupport c :=
    fun c hc => hcf₀ _ (himage.subset (mem_image_of_mem _ hc))
  have hchains : chains Comparable f₀ {τ ∈ baseFaces K | τ.Nonempty}
      = chains CellComparable (f₀ ∘ cellSupport) (cells (baseFaces K) F₀) := by
    rw [← himage]
    refine chains_image hinj ?_
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ _ ⟨y, ⟨hy, -⟩, rfl⟩
    rw [Comparable, CellComparable, sign_coord_eq hx hy, sign_coord_eq hy hx]
  have h₁ : Linked carrier (baseFaces K) (labelledFaces K)
      (chains Comparable f₀ {τ ∈ baseFaces K | τ.Nonempty}) :=
    linked_chains_faces (car := carrier) hK (empty_mem_baseFaces K) infinite_carrier_eq
      baseLabel_injective carrier_baseLabel fun τ hτ hne => hcf₀ τ ⟨hτ, hne⟩
  rw [hchains] at h₁
  refine h₁.trans (linked_chains_refinement hK (empty_mem_baseFaces K) infinite_carrier_eq hF₀
    (fun c _ => ⟨φ, fun x _ _ j => rfl⟩)
    (hf₀.comp hinj fun c hc => himage.subset (mem_image_of_mem _ hc)) hcar₀ hf hcf)

end Faces

variable [Fintype V] [Fintype W]

/-- The position of an index of the cells of the first complex among those of the second. -/
def indexMap {m n : ℕ} :
    W ⊕ (Fin 0 ⊕ Fin m) ⊕ (V ⊕ Fin n) → V ⊕ (Fin 0 ⊕ Fin n) ⊕ (W ⊕ Fin m) :=
  Sum.elim (fun w => Sum.inr (Sum.inr (Sum.inl w)))
    (Sum.elim (Sum.elim (fun k => k.elim0) fun j => Sum.inr (Sum.inr (Sum.inr j)))
      (Sum.elim Sum.inl fun i => Sum.inr (Sum.inl (Sum.inr i))))

omit [Fintype V] [Fintype W] in
/-- Every index is reached. -/
theorem indexMap_surjective {m n : ℕ} :
    Function.Surjective (indexMap (V := V) (W := W) (m := m) (n := n)) := by
  rintro (v | (k | i) | (w | j))
  exacts [⟨Sum.inr (Sum.inr (Sum.inl v)), rfl⟩, k.elim0, ⟨Sum.inr (Sum.inr (Sum.inr i)), rfl⟩,
    ⟨Sum.inl w, rfl⟩, ⟨Sum.inr (Sum.inl (Sum.inr j)), rfl⟩]

/-- Piecewise-linearly homeomorphic complexes have a common subdivision up to renaming, linked to
both, with positions of the vertices for which the homeomorphism is linear on each simplex. The
carrier of a vertex is the set of non-zero coordinates of its position, on either side. -/
theorem exists_common_subdivision [DecidableEq V] [DecidableEq W]
    {L : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex V} (g : PLHomeomorph L K) :
    ∃ (A : Set (Finset (Label W))) (e : Label W → Label V) (p : Label W → W → ℝ),
      Linked carrier (baseFaces L) (labelledFaces L) A ∧
      InjOn e (verts A) ∧
      Linked carrier (baseFaces K) (labelledFaces K) (Finset.image e '' A) ∧
      (∀ x ∈ verts A,
        p x ∈ closedSimplex (carrier x) ∧ g.toFun (p x) ∈ closedSimplex (carrier (e x))) ∧
      (∀ s ∈ A, ∀ a : Label W → ℝ, (∀ x ∈ s, 0 ≤ a x) → ∑ x ∈ s, a x = 1 →
        g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x)) ∧
      ∀ x ∈ verts A, (∀ w, w ∈ carrier x ↔ p x w ≠ 0) ∧
        ∀ v, v ∈ carrier (e x) ↔ g.toFun (p x) v ≠ 0 := by
  classical
  obtain hV | hV := isEmpty_or_nonempty V
  · have hW : IsEmpty W := ⟨fun w => by
      have h : (Pi.single w 1 : W → ℝ) ∈ geometricRealization L :=
        mem_iUnion₂.2 ⟨{w}, L.singleton_mem w, single_mem_stdSimplex ℝ w,
          fun u hu => Pi.single_eq_of_ne (by simpa using hu) 1⟩
      obtain ⟨t, -, ht, -⟩ := mem_iUnion₂.1 (g.mapsTo h)
      simpa using ht.2⟩
    have : IsEmpty (Label W) := ⟨fun x => hW.elim' (carrier_nonempty x).choose⟩
    have hA : Finset.image (isEmptyElim : Label W → Label V) '' labelledFaces L
        = labelledFaces K := by
      have hsing : ∀ (Z : Set (Finset (Label V))), ∅ ∈ Z → Z = {∅} := fun Z h =>
        eq_singleton_iff_unique_mem.2 ⟨h, fun s _ => Finset.eq_empty_of_forall_notMem fun x =>
          hV.elim' (carrier_nonempty x).choose⟩
      rw [hsing (Finset.image _ '' labelledFaces L) ⟨∅, ⟨∅, empty_mem_baseFaces L, rfl⟩, rfl⟩,
        hsing (labelledFaces K) ⟨∅, empty_mem_baseFaces K, rfl⟩]
    refine ⟨labelledFaces L, isEmptyElim, fun _ => 0, Linked.refl _, fun x => isEmptyElim x,
      Linked.of_eq hA.symm, fun x => isEmptyElim x, fun s _ a _ h => ?_, fun x => isEmptyElim x⟩
    simp [Finset.eq_empty_of_forall_notMem (s := s) fun x => isEmptyElim x] at h
  obtain hW | hW := isEmpty_or_nonempty W
  · have h : (Pi.single hV.some 1 : V → ℝ) ∈ geometricRealization K :=
      mem_iUnion₂.2 ⟨{hV.some}, K.singleton_mem _, single_mem_stdSimplex ℝ _,
        fun u hu => Pi.single_eq_of_ne (by simpa using hu) 1⟩
    obtain ⟨t, -, ht, -⟩ := mem_iUnion₂.1 (g.mapsTo_inv h)
    exact absurd ht.2 (by simp)
  let g' : PLHomeomorph K L := ⟨g.invFun, g.toFun, g.mapsTo_inv, g.mapsTo, g.rightInvOn,
    g.leftInvOn, g.isPiecewiseAffineOn_inv, g.isPiecewiseAffineOn⟩
  obtain ⟨m, ψ, hψ⟩ := exists_linearizing_family_map g
  obtain ⟨n, φ, hφ⟩ := exists_linearizing_family_map g'
  set G := coneMap g.toFun
  set G' := coneMap g.invFun
  have hG : MapsTo G (coneOn (baseFaces L)) (coneOn (baseFaces K)) := mapsTo_coneMap g.mapsTo
  have hG' : MapsTo G' (coneOn (baseFaces K)) (coneOn (baseFaces L)) := mapsTo_coneMap g.mapsTo_inv
  have hGG' : LeftInvOn G' G (coneOn (baseFaces L)) := coneMap_leftInvOn g.mapsTo g.leftInvOn
  have hG'G : LeftInvOn G G' (coneOn (baseFaces K)) := coneMap_leftInvOn g.mapsTo_inv g.rightInvOn
  have hGne : ∀ {x}, x ∈ coneOn (baseFaces L) → x ≠ 0 → G x ≠ 0 := fun {x} hx hne h =>
    hne (by rw [← hGG' hx, h]; exact coneMap_zero _)
  have hG'ne : ∀ {y}, y ∈ coneOn (baseFaces K) → y ≠ 0 → G' y ≠ 0 := fun {y} hy hne h =>
    hne (by rw [← hG'G hy, h]; exact coneMap_zero _)
  -- the two refined families
  set F : Fin 0 ⊕ Fin m → (W → ℝ) → ℝ := Sum.elim Fin.elim0 fun j x => ψ j x with hF
  set H : V ⊕ Fin n → (W → ℝ) → ℝ := Sum.elim (fun v x => G x v) fun i x => φ i (G x) with hH
  set F' : Fin 0 ⊕ Fin n → (V → ℝ) → ℝ := Sum.elim Fin.elim0 fun i y => φ i y with hF'
  set H' : W ⊕ Fin m → (V → ℝ) → ℝ := Sum.elim (fun w y => G' y w) fun j y => ψ j (G' y) with hH'
  have signs_eq : ∀ x ∈ coneOn (baseFaces L),
      signs (Sum.elim F H) x = signs (Sum.elim F' H') (G x) ∘ indexMap := fun x hx => by
    funext i
    rcases i with w | (k | j) | (v | i)
    · simp [signs, withCoords, indexMap, hH', hGG' hx]
    · exact k.elim0
    · simp [signs, withCoords, indexMap, hF, hH', hGG' hx]
    · simp [signs, withCoords, indexMap, hH]
    · simp [signs, withCoords, indexMap, hH, hF']
  set cL := cells (baseFaces L) (Sum.elim F H) with hcL
  set cK := cells (baseFaces K) (Sum.elim F' H') with hcK
  have himage : (· ∘ indexMap) '' cK = cL := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨y, ⟨hy, hy0⟩, rfl⟩, rfl⟩
      refine ⟨G' y, ⟨hG' hy, hG'ne hy hy0⟩, ?_⟩
      rw [signs_eq _ (hG' hy), hG'G hy]
    · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨_, ⟨G x, ⟨hG hx, hGne hx hx0⟩, rfl⟩, (signs_eq x hx).symm⟩
  obtain ⟨f₁, hf₁, hcf₁⟩ := exists_naming (car := carrier)
    (Set.toFinite (cells (baseFaces L) F)) cellSupport (fun c => cellSupport_nonempty)
    infinite_carrier_eq
  obtain ⟨f₂, hf₂, hcf₂⟩ := exists_naming (car := carrier) (Set.toFinite cL) cellSupport
    (fun c => cellSupport_nonempty) infinite_carrier_eq
  obtain ⟨f₁', hf₁', hcf₁'⟩ := exists_naming (car := carrier)
    (Set.toFinite (cells (baseFaces K) F')) cellSupport (fun c => cellSupport_nonempty)
    infinite_carrier_eq
  obtain ⟨f₂', hf₂', hcf₂'⟩ := exists_naming (car := carrier) (Set.toFinite cK) cellSupport
    (fun c => cellSupport_nonempty) infinite_carrier_eq
  have hFlin : IsPiecewiseLinearFamily (baseFaces L) F := by
    have e : F = fun i x => Sum.elim (Fin.elim0 : Fin 0 → (W → ℝ) →ₗ[ℝ] ℝ) ψ i x := by
      funext i x
      rcases i with k | j
      exacts [k.elim0, rfl]
    rw [e]
    exact isPiecewiseLinearFamily_of_linear _
  have hFlin' : IsPiecewiseLinearFamily (baseFaces K) F' := by
    have e : F' = fun i x => Sum.elim (Fin.elim0 : Fin 0 → (V → ℝ) →ₗ[ℝ] ℝ) φ i x := by
      funext i x
      rcases i with k | j
      exacts [k.elim0, rfl]
    rw [e]
    exact isPiecewiseLinearFamily_of_linear _
  -- the homeomorphism is linear on the closed cells
  have hlin : ∀ c ∈ cells (baseFaces L) F, ∃ l : (W → ℝ) →ₗ[ℝ] (V → ℝ),
      ∀ x ∈ coneOn (baseFaces L), IsFace (signs F x) c → G x = l x := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨l, hl⟩ := hψ _ ⟨x₀, hx₀, rfl⟩
    exact ⟨l, fun x hx h => hl x hx fun i => by
      rcases i with w | j
      exacts [h (Sum.inl w), h (Sum.inr (Sum.inr j))]⟩
  have hlin' : ∀ c ∈ cells (baseFaces K) F', ∃ l : (V → ℝ) →ₗ[ℝ] (W → ℝ),
      ∀ y ∈ coneOn (baseFaces K), IsFace (signs F' y) c → G' y = l y := by
    rintro _ ⟨y₀, hy₀, rfl⟩
    obtain ⟨l, hl⟩ := hφ _ ⟨y₀, hy₀, rfl⟩
    exact ⟨l, fun y hy h => hl y hy fun i => by
      rcases i with v | j
      exacts [h (Sum.inl v), h (Sum.inr (Sum.inr j))]⟩
  have hL : Linked carrier (baseFaces L) (labelledFaces L) (chains CellComparable f₂ cL) := by
    refine (linked_chains_cells_linear ψ hf₁ hcf₁).trans (linked_chains_refinement
      (isLowerSet_baseFaces L) (empty_mem_baseFaces L) infinite_carrier_eq hFlin (fun c hc => ?_)
      hf₁ hcf₁ hf₂ hcf₂)
    obtain ⟨l, hl⟩ := hlin c hc
    refine ⟨Sum.elim (fun v => LinearMap.proj v ∘ₗ l) fun i => φ i ∘ₗ l, fun x hx h j => ?_⟩
    rcases j with v | i <;> simp [hH, hl x hx h]
  have hK : Linked carrier (baseFaces K) (labelledFaces K) (chains CellComparable f₂' cK) := by
    refine (linked_chains_cells_linear φ hf₁' hcf₁').trans (linked_chains_refinement
      (isLowerSet_baseFaces K) (empty_mem_baseFaces K) infinite_carrier_eq hFlin' (fun c hc => ?_)
      hf₁' hcf₁' hf₂' hcf₂')
    obtain ⟨l, hl⟩ := hlin' c hc
    refine ⟨Sum.elim (fun w => LinearMap.proj w ∘ₗ l) fun j => ψ j ∘ₗ l, fun y hy h j => ?_⟩
    rcases j with w | i <;> simp [hH', hl y hy h]
  -- the renaming and the positions
  let e : Label W → Label V := fun x =>
    if h : ∃ d ∈ cK, f₂ (d ∘ indexMap) = x then f₂' h.choose else baseLabel hV.some
  have hinj : InjOn (fun d => d ∘ indexMap (V := V) (W := W) (m := m) (n := n)) cK :=
    indexMap_surjective.injective_comp_right.injOn
  have he : ∀ d ∈ cK, e (f₂ (d ∘ indexMap)) = f₂' d := fun d hd => by
    have h : ∃ d' ∈ cK, f₂ (d' ∘ indexMap) = f₂ (d ∘ indexMap) := ⟨d, hd, rfl⟩
    simp only [e, dif_pos h]
    rw [hinj h.choose_spec.1 hd (hf₂ (himage.subset (mem_image_of_mem _ h.choose_spec.1))
      (himage.subset (mem_image_of_mem _ hd)) h.choose_spec.2)]
  have hchains : Finset.image e '' chains CellComparable f₂ cL
      = chains CellComparable f₂' cK := by
    rw [image_chains, ← himage, chains_image (R' := CellComparable) hinj]
    · ext s
      constructor <;> rintro ⟨C, hC, hR, rfl⟩ <;>
        refine ⟨C, hC, hR, Finset.image_congr fun d hd => ?_⟩
      exacts [(he d (hC hd)).symm, he d (hC hd)]
    · intro d _ d' _
      exact or_congr (indexMap_surjective.forall (p := fun i => SignLE (d i) (d' i))).symm
        (indexMap_surjective.forall (p := fun i => SignLE (d' i) (d i))).symm
  let pt : Label W → W → ℝ := fun x =>
    if h : ∃ y, (y ∈ coneOn (baseFaces L) \ {0}) ∧ f₂ (signs (Sum.elim F H) y) = x
      then h.choose else 0
  have hpt : ∀ d ∈ cL, pt (f₂ d) ∈ coneOn (baseFaces L) \ {0} ∧
      signs (Sum.elim F H) (pt (f₂ d)) = d := by
    rintro _ ⟨y, hy, rfl⟩
    have h : ∃ y', (y' ∈ coneOn (baseFaces L) \ {0}) ∧
        f₂ (signs (Sum.elim F H) y') = f₂ (signs (Sum.elim F H) y) := ⟨y, hy, rfl⟩
    simp only [pt, dif_pos h]
    exact ⟨h.choose_spec.1, hf₂ ⟨_, h.choose_spec.1, rfl⟩ ⟨y, hy, rfl⟩ h.choose_spec.2⟩
  let p : Label W → W → ℝ := fun x => (∑ w, pt x w)⁻¹ • pt x
  have hp : ∀ d ∈ cL, p (f₂ d) ∈ coneOn (baseFaces L) ∧ ∑ w, p (f₂ d) w = 1 ∧
      IsFace (signs F (p (f₂ d))) (cellProj d) := fun d hd => by
    obtain ⟨⟨hy, hy0⟩, hyd⟩ := hpt d hd
    obtain ⟨hpos, hr⟩ := sum_pos_and_smul_mem hy hy0
    have hc := (hFlin.combination ⟨hy, hy0⟩ hy (IsFace.refl _) (a := (∑ w, pt (f₂ d) w)⁻¹)
      (b := 0) (inv_pos.2 hpos) le_rfl)
    simp only [zero_smul, add_zero] at hc
    exact ⟨hc.1.1, sum_eq_one_of_mem hr, by
      change IsFace (signs F ((∑ w, pt (f₂ d) w)⁻¹ • pt (f₂ d))) _
      rw [hc.2, ← cellProj_signs (H := H), hyd]
      exact IsFace.refl _⟩
  refine ⟨chains CellComparable f₂ cL, e, p, hL, ?_, hchains ▸ hK, ?_, ?_, ?_⟩
  · rw [verts_chains, ← himage]
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩ _ ⟨_, ⟨d', hd', rfl⟩, rfl⟩ h
    rw [he d hd, he d' hd'] at h
    rw [hf₂' hd hd' h]
  · rw [verts_chains]
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨⟨hy, hy0⟩, hyd⟩ := hpt d hd
    obtain ⟨hpos, hr⟩ := sum_pos_and_smul_mem hy hy0
    obtain ⟨d', hd', hdd'⟩ := himage.symm.subset hd
    refine ⟨⟨⟨fun w => mul_nonneg (inv_nonneg.2 hpos.le) (hy.1 w), sum_eq_one_of_mem hr⟩,
      fun w hw => ?_⟩, ?_⟩
    · rw [hcf₂ d hd, ← hyd, mem_cellSupport, not_not] at hw
      simp [p, hw]
    · have hgr := g.mapsTo hr
      obtain ⟨t, -, ht, -⟩ := mem_iUnion₂.1 hgr
      refine ⟨ht, fun v hv => ?_⟩
      have hd₀ : d' = signs (Sum.elim F' H') (G (pt (f₂ d))) :=
        indexMap_surjective.injective_comp_right (hdd'.trans (hyd.symm.trans (signs_eq _ hy)))
      subst hdd'
      rw [he d' hd', hcf₂' d' hd', hd₀, mem_cellSupport, not_not] at hv
      exact (mul_eq_zero.1 hv).resolve_left hpos.ne'
  · rintro s ⟨C, hC, hR, rfl⟩ a ha hsum
    have hne : C.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.1 h] at hsum
    obtain ⟨top, htop, hmin⟩ := C.exists_min_image
      (fun d => (Finset.univ.filter fun i => d i = 0).card) hne
    have hface : ∀ d ∈ C, IsFace d top := fun d hd => by
      rcases eq_or_ne d top with rfl | h
      · exact IsFace.refl _
      · rcases hR hd htop h with h' | h'
        · exact h'
        · exact absurd (h'.eq_of_card_zero_le (hmin d hd)).symm h
    obtain ⟨l, hl⟩ := hlin _ (cellProj_mem (hC htop))
    have hg : ∀ z, z ∈ coneOn (baseFaces L) → IsFace (signs F z) (cellProj top) → ∑ w, z w = 1 →
        g.toFun z = l z := fun z hz hzf hz1 => by
      rw [← hl z hz hzf]
      simp [G, coneMap, hz1]
    have hpF : ∀ x ∈ C.image f₂, p x ∈ coneOn (baseFaces L) ∧ ∑ w, p x w = 1 ∧
        IsFace (signs F (p x)) (cellProj top) := fun x hx => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h₁, h₂, h₃⟩ := hp d (hC hd)
      exact ⟨h₁, h₂, h₃.trans (hface d hd).cellProj⟩
    obtain ⟨hz, hzf⟩ := hFlin.sum_mem (cellProj_mem (hC htop)) (C.image f₂) a p ha
      fun x hx => ⟨(hpF x hx).1, (hpF x hx).2.2⟩
    rw [hg _ hz hzf ?_, map_sum]
    · exact Finset.sum_congr rfl fun x hx => by
        rw [map_smul, hg _ (hpF x hx).1 (hpF x hx).2.2 (hpF x hx).2.1]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, ← hsum]
      exact Finset.sum_congr rfl fun x hx => by rw [← Finset.mul_sum, (hpF x hx).2.1, mul_one]
  · rw [verts_chains]
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨⟨hy, hy0⟩, hyd⟩ := hpt d hd
    obtain ⟨hpos, hr⟩ := sum_pos_and_smul_mem hy hy0
    obtain ⟨d', hd', hdd'⟩ := himage.symm.subset hd
    refine ⟨fun w => ?_, fun v => ?_⟩
    · rw [hcf₂ d hd, ← hyd, mem_cellSupport]
      simp [p, hyd, hpos.ne']
    · have hd₀ : d' = signs (Sum.elim F' H') (G (pt (f₂ d))) :=
        indexMap_surjective.injective_comp_right (hdd'.trans (hyd.symm.trans (signs_eq _ hy)))
      subst hdd'
      rw [he d' hd', hcf₂' d' hd']
      conv_lhs => rw [hd₀, mem_cellSupport]
      exact mul_ne_zero_iff_left hpos.ne'

end Canon.Stellar

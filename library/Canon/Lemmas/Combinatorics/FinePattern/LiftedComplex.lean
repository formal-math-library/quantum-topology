/-
The universal cover of a complex as a region.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Canon.Lemmas.Combinatorics.FinePattern.Region
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# The lift of a complex along a cocycle

A labelling of the edges of a complex by a group that is trivial around triangles lifts the
complex to pairs of a group element and a vertex, with the group acting freely and the vertex
below as colour. When the labelling is universal among all such labellings the lift is simply
connected: a labelling of the lift is one of the complex with values in a wreath product.

## Main definitions and results

* `FinePattern.IsCocycle`, `FinePattern.IsUniversalCocycle`.
* `FinePattern.liftFaces`: the lifted complex.
* `FinePattern.isSimplyConnectedComplex_liftFaces`: the lift by a universal cocycle is simply
  connected.
* `FinePattern.isSimplyConnectedComplex_liftFaces_map`: along an injective homomorphism the lift
  is a disjoint union of simply connected ones, one for each coset of the image.
* `FinePattern.liftRegion`: the lift as a region.
-/

namespace FinePattern

variable {ι : Type} [DecidableEq ι] {π : Type} [Group π]

/-- A labelling of the edges inverse on reversed edges and trivial around triangles. -/
structure IsCocycle (K : Set (Finset ι)) {H : Type} [Group H] (ω : ι → ι → H) : Prop where
  /-- Reversed edges have inverse labels. -/
  mul_symm : ∀ a c, a ≠ c → ({a, c} : Finset ι) ∈ K → ω a c * ω c a = 1
  /-- Around a triangle the labels cancel. -/
  triangle : ∀ a c d, a ≠ c → c ≠ d → a ≠ d → ({a, c, d} : Finset ι) ∈ K →
    ω a c * ω c d * ω d a = 1

/-- A cocycle through which every other factors up to a change by vertices, by homomorphisms that
split every homomorphism carrying the other back to it. -/
structure IsUniversalCocycle (K : Set (Finset ι)) (ω : ι → ι → π) : Prop
    extends IsCocycle K ω where
  /-- Every cocycle factors. -/
  exists_hom : ∀ (H : Type) [Group H] (N : ι → ι → H), IsCocycle K N →
    ∃ (ψ : π →* H) (f : ι → H),
      (∀ a c, a ≠ c → ({a, c} : Finset ι) ∈ K → N a c = (f a)⁻¹ * ψ (ω a c) * f c) ∧
      ∀ r : H →* π, (∀ a c, a ≠ c → ({a, c} : Finset ι) ∈ K → r (N a c) = ω a c) →
        ∀ g, r (ψ g) = g

variable [DecidableEq π]

/-- The lifts of the faces: one vertex over each vertex of a face, differing by the labels. -/
def liftFaces (K : Set (Finset ι)) (ω : ι → ι → π) : Set (Finset (π × ι)) :=
  {s | s.image Prod.snd ∈ K ∧ Set.InjOn Prod.snd (s : Set (π × ι)) ∧
    ∀ a ∈ s, ∀ c ∈ s, a ≠ c → c.1 = a.1 * ω a.2 c.2}

variable {K : Set (Finset ι)} {ω : ι → ι → π}

omit [DecidableEq π] in
/-- The ends of a lifted edge differ by its label. -/
theorem fst_of_mem_liftFaces {s : Finset (π × ι)} (hs : s ∈ liftFaces K ω) {a c : π × ι}
    (ha : a ∈ s) (hc : c ∈ s) (hne : a ≠ c) : a.2 ≠ c.2 ∧ c.1 = a.1 * ω a.2 c.2 :=
  ⟨fun h => hne (hs.2.1 ha hc h), hs.2.2 a ha c hc hne⟩

/-- An edge lifts from each lift of its first vertex. -/
theorem pair_mem_liftFaces (hω : IsCocycle K ω) {i j : ι} (hne : i ≠ j)
    (h : ({i, j} : Finset ι) ∈ K) (g : π) :
    ({(g, i), (g * ω i j, j)} : Finset (π × ι)) ∈ liftFaces K ω := by
  refine ⟨by simpa using h, ?_, ?_⟩
  · intro a ha c hc e
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | rfl | exact absurd e hne | exact absurd e hne.symm
  · intro a ha c hc hac
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact absurd rfl hac
    · rfl
    · rw [mul_assoc, hω.mul_symm i j hne h, mul_one]
    · exact absurd rfl hac

omit [DecidableEq π] in
/-- The lift contains the edges of its triangles. -/
theorem isClosedComplex_liftFaces (hK : IsClosedComplex K) :
    IsClosedComplex (liftFaces K ω) := by
  intro t ht h3 e he h2
  refine ⟨hK _ ht.1 ?_ _ (Finset.image_subset_image he) ?_, ht.2.1.mono (Finset.coe_subset.2 he),
    fun a ha c hc => ht.2.2 a (he ha) c (he hc)⟩
  · rw [Finset.card_image_of_injOn ht.2.1, h3]
  · rw [Finset.card_image_of_injOn (ht.2.1.mono (Finset.coe_subset.2 he)), h2]

/-- The group moves lifted faces to lifted faces. -/
theorem image_mem_liftFaces (g : π) {s : Finset (π × ι)} (hs : s ∈ liftFaces K ω) :
    s.image ((Equiv.mulLeft g).prodCongr (Equiv.refl ι)) ∈ liftFaces K ω := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.image_image]
    exact hs.1
  · intro a ha c hc e
    simp only [Finset.coe_image, Set.mem_image] at ha hc
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hc
    exact congrArg _ (hs.2.1 ha hc e)
  · intro a ha c hc hne
    simp only [Finset.mem_image] at ha hc
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hc
    show g * c.1 = g * a.1 * ω a.2 c.2
    rw [hs.2.2 a ha c hc fun h => hne (h ▸ rfl), mul_assoc]

/-- **The lift by a universal cocycle is simply connected.** -/
theorem isSimplyConnectedComplex_liftFaces (hK : IsClosedComplex K)
    (hω : IsUniversalCocycle K ω) : IsSimplyConnectedComplex.{0, 0} (liftFaces K ω) := by
  intro H _ Ω h₂ h₃
  classical
  let N : ι → ι → RegularWreathProduct H π :=
    fun i j => ⟨fun x => Ω (x⁻¹, i) (x⁻¹ * ω i j, j), ω i j⟩
  have hN : IsCocycle K N := by
    constructor
    · intro i j hne h
      refine RegularWreathProduct.ext (funext fun x => ?_) (hω.mul_symm i j hne h)
      show Ω (x⁻¹, i) (x⁻¹ * ω i j, j) *
        Ω (((ω i j)⁻¹ * x)⁻¹, j) (((ω i j)⁻¹ * x)⁻¹ * ω j i, i) = 1
      rw [mul_inv_rev, inv_inv, mul_assoc, hω.mul_symm i j hne h, mul_one]
      exact h₂ _ _ (fun e => hne (congrArg Prod.snd e))
        (pair_mem_liftFaces hω.toIsCocycle hne h _)
    · intro i j k hij hjk hik h
      have hcard : ({i, j, k} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
      have mem : ∀ u w, u ≠ w → u ∈ ({i, j, k} : Finset ι) → w ∈ ({i, j, k} : Finset ι) →
          ({u, w} : Finset ι) ∈ K := fun u w huw hu hw =>
        hK _ h hcard _ (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))
          (Finset.card_pair huw)
      have h1 := hω.triangle i j k hij hjk hik h
      refine RegularWreathProduct.ext (funext fun x => ?_) h1
      show Ω (x⁻¹, i) (x⁻¹ * ω i j, j) *
        Ω (((ω i j)⁻¹ * x)⁻¹, j) (((ω i j)⁻¹ * x)⁻¹ * ω j k, k) *
        Ω (((ω i j * ω j k)⁻¹ * x)⁻¹, k) (((ω i j * ω j k)⁻¹ * x)⁻¹ * ω k i, i) = 1
      rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_assoc x⁻¹ (ω i j * ω j k) (ω k i), h1,
        mul_one, ← mul_assoc x⁻¹]
      have hij' := hω.mul_symm i j hij (mem i j hij (by simp) (by simp))
      have hjk' := hω.mul_symm j k hjk (mem j k hjk (by simp) (by simp))
      have hki' := hω.mul_symm k i hik.symm (mem k i hik.symm (by simp) (by simp))
      have hne' : ∀ {u w : ι} (a c : π), u ≠ w → ((a, u) : π × ι) ≠ (c, w) :=
        fun a c hu e => hu (congrArg Prod.snd e)
      refine h₃ _ _ _ (hne' _ _ hij) (hne' _ _ hjk) (hne' _ _ hik) ⟨by simpa using h, ?_, ?_⟩
      · intro a ha c hc e
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hc
        rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
          first
          | rfl
          | exact absurd e hij
          | exact absurd e hij.symm
          | exact absurd e hjk
          | exact absurd e hjk.symm
          | exact absurd e hik
          | exact absurd e hik.symm
      · have hik' : ω i j * ω j k = ω i k := by
          rw [mul_eq_one_iff_eq_inv.1 h1]
          exact inv_eq_of_mul_eq_one_right hki'
        intro a ha c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
          first | exact absurd rfl hac | rfl | skip
        · show x⁻¹ * ω i j * ω j k = x⁻¹ * ω i k
          rw [mul_assoc, hik']
        · show x⁻¹ = x⁻¹ * ω i j * ω j i
          rw [mul_assoc, hij', mul_one]
        · show x⁻¹ = x⁻¹ * ω i j * ω j k * ω k i
          rw [mul_assoc, mul_assoc, ← mul_assoc (ω i j), h1, mul_one]
        · show x⁻¹ * ω i j = x⁻¹ * ω i j * ω j k * ω k j
          rw [mul_assoc (x⁻¹ * ω i j), hjk', mul_one]
  obtain ⟨ψ, φ, hφ, hr⟩ := hω.exists_hom _ N hN
  let r : RegularWreathProduct H π →* π := RegularWreathProduct.rightHom
  have hrψ : ∀ g, r (ψ g) = g := hr r fun _ _ _ _ => rfl
  let P : π × ι → RegularWreathProduct H π := fun v => ψ (v.1 * (r (φ v.2))⁻¹) * φ v.2
  refine ⟨fun v => (P v).left 1, fun a c hne h => ?_⟩
  obtain ⟨hne2, hc1⟩ := fst_of_mem_liftFaces h (by simp : a ∈ _) (by simp : c ∈ _) hne
  have hK' : ({a.2, c.2} : Finset ι) ∈ K := by simpa using h.1
  have hω' : (r (φ a.2))⁻¹ * ω a.2 c.2 = ω a.2 c.2 * (r (φ c.2))⁻¹ := by
    have e : ω a.2 c.2 = r ((φ a.2)⁻¹ * ψ (ω a.2 c.2) * φ c.2) :=
      congrArg r (hφ a.2 c.2 hne2 hK')
    rw [map_mul, map_mul, map_inv, hrψ] at e
    rw [eq_mul_inv_iff_mul_eq]
    exact e.symm
  have hP : P a * N a.2 c.2 = P c := by
    show ψ (a.1 * (r (φ a.2))⁻¹) * φ a.2 * N a.2 c.2 = ψ (c.1 * (r (φ c.2))⁻¹) * φ c.2
    rw [hφ a.2 c.2 hne2 hK', hc1, mul_assoc a.1, ← hω', ← mul_assoc a.1, map_mul (f := ψ) _ (ω _ _)]
    group
  have hPa : (P a).right = a.1 := by
    show r (P a) = a.1
    rw [map_mul, hrψ, inv_mul_cancel_right]
  simp only [← hP]
  show Ω a c = ((P a).left 1)⁻¹ * ((P a).left 1 * Ω (((P a).right⁻¹ * 1)⁻¹, a.2)
    (((P a).right⁻¹ * 1)⁻¹ * ω a.2 c.2, c.2))
  rw [inv_mul_cancel_left, mul_one, inv_inv, hPa, ← hc1]

section Map

variable {G : Type} [Group G] [DecidableEq G] (j : π →* G)

omit [DecidableEq π] [DecidableEq G] in
/-- A cocycle is carried along homomorphisms. -/
theorem IsCocycle.map (hω : IsCocycle K ω) : IsCocycle K fun a c => j (ω a c) where
  mul_symm a c hne h := by rw [← map_mul, hω.mul_symm a c hne h, map_one]
  triangle a c d h₁ h₂ h₃ h := by
    rw [← map_mul, ← map_mul, hω.triangle a c d h₁ h₂ h₃ h, map_one]

omit [DecidableEq π] in
/-- A translate of the lift lies in the lift along a homomorphism. -/
theorem image_translate_mem_liftFaces (t : G)
    {s : Finset (π × ι)} (hs : s ∈ liftFaces K ω) :
    s.image (fun v => (t * j v.1, v.2)) ∈ liftFaces K fun a c => j (ω a c) := by
  refine ⟨by rw [Finset.image_image]; exact hs.1, ?_, ?_⟩
  · intro a ha c hc e
    simp only [Finset.coe_image, Set.mem_image] at ha hc
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hc
    exact congrArg (fun v : π × ι => (t * j v.1, v.2)) (hs.2.1 ha hc e)
  · intro a ha c hc hne
    simp only [Finset.mem_image] at ha hc
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hc
    show t * j c.1 = t * j a.1 * j (ω a.2 c.2)
    rw [hs.2.2 a ha c hc fun h => hne (h ▸ rfl), map_mul, mul_assoc]

/-- **The lift along an injective homomorphism is simply connected**, one copy of the universal
cover over each coset of the image. -/
theorem isSimplyConnectedComplex_liftFaces_map (hK : IsClosedComplex K)
    (hω : IsUniversalCocycle K ω) (hj : Function.Injective j) :
    IsSimplyConnectedComplex.{0, 0} (liftFaces K fun a c => j (ω a c)) := by
  intro H _ Ω h₂ h₃
  classical
  let rep : G → G := fun g => (Quotient.mk (QuotientGroup.leftRel j.range) g).out
  have hrep : ∀ g, ∃ x, rep g * j x = g := fun g => by
    obtain ⟨x, hx⟩ := (QuotientGroup.leftRel_apply.1
      (Quotient.mk_out (s := QuotientGroup.leftRel j.range) g) : (rep g)⁻¹ * g ∈ j.range)
    exact ⟨x, by rw [hx, mul_inv_cancel_left]⟩
  choose pos hpos using hrep
  have hT : ∀ (t : G) (a c : π × ι), a ≠ c → (t * j a.1, a.2) ≠ (t * j c.1, c.2) :=
    fun t a c hne e => hne (Prod.ext (hj (mul_left_cancel (congrArg Prod.fst e)))
      (congrArg Prod.snd e : _))
  have hsc : ∀ t : G, ∃ f : π × ι → H, ∀ a c, a ≠ c →
      ({a, c} : Finset (π × ι)) ∈ liftFaces K ω →
        Ω (t * j a.1, a.2) (t * j c.1, c.2) = (f a)⁻¹ * f c := fun t =>
    isSimplyConnectedComplex_liftFaces hK hω H (fun a c => Ω (t * j a.1, a.2) (t * j c.1, c.2))
      (fun a c hne h => h₂ _ _ (hT t a c hne) (by
        simpa using image_translate_mem_liftFaces j t h))
      (fun a c d n₁ n₂ n₃ h => h₃ _ _ _ (hT t a c n₁) (hT t c d n₂) (hT t a d n₃) (by
        simpa using image_translate_mem_liftFaces j t h))
  choose f hf using hsc
  refine ⟨fun v => f (rep v.1) (pos v.1, v.2), fun a c hne h => ?_⟩
  obtain ⟨hne2, hc1⟩ := fst_of_mem_liftFaces h (by simp : a ∈ _) (by simp : c ∈ _) hne
  have hK' : ({a.2, c.2} : Finset ι) ∈ K := by simpa using h.1
  have hrepeq : rep c.1 = rep a.1 := by
    refine congrArg Quotient.out (Quotient.sound (QuotientGroup.leftRel_apply.2 ?_))
    rw [hc1, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem ⟨_, rfl⟩
  have hposeq : pos c.1 = pos a.1 * ω a.2 c.2 := hj (mul_left_cancel (a := rep a.1) (by
    rw [map_mul, ← mul_assoc, hpos a.1, ← hc1, ← hrepeq, hpos c.1]))
  have := hf (rep a.1) (pos a.1, a.2) (pos c.1, c.2) (fun e => hne2 (congrArg Prod.snd e : _))
    (hposeq ▸ pair_mem_liftFaces hω.toIsCocycle hne2 hK' (pos a.1))
  dsimp only at this
  rw [hpos a.1, ← hrepeq, hpos c.1] at this
  simpa only [hrepeq] using this

end Map

omit [DecidableEq π] in
/-- The successor of a lifted position. -/
def liftNext {Pos : Type} {b : Pos → ι} {next : Equiv.Perm Pos} (hb : IsBoundary K b next)
    (hω : IsCocycle K ω) : Equiv.Perm (π × Pos) where
  toFun p := (p.1 * ω (b p.2) (b (next p.2)), next p.2)
  invFun p := (p.1 * ω (b p.2) (b (next.symm p.2)), next.symm p.2)
  left_inv p := by
    simp only [Equiv.symm_apply_apply]
    rw [mul_assoc,
      hω.mul_symm _ _ (fun e => hb.apply_ne p.2 (hb.injective e).symm) (hb.edge_mem p.2), mul_one]
  right_inv p := by
    have h := hω.mul_symm _ _ (fun e => hb.apply_ne _ (hb.injective e).symm)
      (hb.edge_mem (next.symm p.2))
    rw [Equiv.apply_symm_apply] at h
    simp only [Equiv.apply_symm_apply]
    rw [mul_assoc, mul_eq_one_comm.1 h, mul_one]

/-- The lifted boundary is a boundary. -/
theorem isBoundary_lift {Pos : Type} {b : Pos → ι} {next : Equiv.Perm Pos}
    (hb : IsBoundary K b next) (hω : IsCocycle K ω) :
    IsBoundary (liftFaces K ω) (fun p : π × Pos => (p.1, b p.2)) (liftNext hb hω) where
  injective p q h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.injective h.2)
  apply_ne p h := hb.apply_ne p.2 (congrArg Prod.snd h)
  apply_apply_ne p h := hb.apply_apply_ne p.2 (congrArg Prod.snd h)
  edge_mem p := pair_mem_liftFaces hω (fun e => hb.apply_ne p.2 (hb.injective e).symm)
    (hb.edge_mem p.2) p.1

/-- The lift of a triangulated surface with traces, as a region. -/
def liftRegion {Pos : Type} {b : Pos → ι} {next : Equiv.Perm Pos} (hb : IsBoundary K b next)
    (hω : IsCocycle K ω) [Finite ι] (hsq : ∀ g : π, g ^ 2 = 1 → g = 1) {κ : Type}
    (traces : κ → Set (Finset ι)) :
    Region.{0, 0, 0} π κ where
  Vert := π × ι
  decEq := inferInstance
  faces := liftFaces K ω
  Pos := π × Pos
  next := liftNext hb hω
  bd p := (p.1, b p.2)
  isBoundary := isBoundary_lift hb hω
  act :=
    { toFun := fun g => (Equiv.mulLeft g).prodCongr (Equiv.refl ι)
      map_one' := by ext <;> simp
      map_mul' := fun g h => by ext <;> simp [mul_assoc] }
  act_mem g _ hs := image_mem_liftFaces g hs
  actPos :=
    { toFun := fun g => (Equiv.mulLeft g).prodCongr (Equiv.refl Pos)
      map_one' := by ext <;> simp
      map_mul' := fun g h => by ext <;> simp [mul_assoc] }
  actPos_next g p := by ext <;> simp [liftNext, mul_assoc]
  bd_actPos g p := rfl
  free g a h := mul_eq_right.1 (congrArg Prod.fst h)
  eq_one_of_sq := hsq
  Colour := ι
  decEqColour := inferInstance
  finite := inferInstance
  colour := Prod.snd
  colour_injOn _ hs := hs.2.1
  colour_act _ _ := rfl
  traceEdges i := liftFaces (traces i) ω

omit [DecidableEq ι] [DecidableEq π] in
/-- The group has finitely many orbits of lifted vertices: one for each vertex. -/
theorem exists_mul_eq_lift (v : π × ι) : ∃ g : π, (g * 1, v.2) = v :=
  ⟨v.1, by rw [mul_one]⟩

/-- **Finitely many lifted faces up to the group.** -/
theorem exists_finset_liftFaces [Finite ι] :
    ∃ E : Finset (Finset (π × ι)), ∀ s ∈ liftFaces K ω, s.Nonempty →
      ∃ g : π, s.image ((Equiv.mulLeft g).prodCongr (Equiv.refl ι)) ∈ E := by
  classical
  have := Fintype.ofFinite ι
  let at₁ : Finset ι × ι → Finset (π × ι) := fun p =>
    p.1.image fun k => if k = p.2 then (1, p.2) else (ω p.2 k, k)
  refine ⟨Finset.univ.image at₁, fun s hs hne => ?_⟩
  obtain ⟨v, hv⟩ := hne
  refine ⟨v.1⁻¹, Finset.mem_image.2 ⟨(s.image Prod.snd, v.2), Finset.mem_univ _, ?_⟩⟩
  rw [show at₁ (s.image Prod.snd, v.2) = _ from Finset.image_image]
  refine Finset.image_congr fun c hc => ?_
  show (if c.2 = v.2 then ((1 : π), v.2) else (ω v.2 c.2, c.2)) = (v.1⁻¹ * c.1, c.2)
  split_ifs with h
  · rw [hs.2.1 hc hv h, inv_mul_cancel]
  · rw [hs.2.2 v hv c hc fun e => h (e ▸ rfl), inv_mul_cancel_left]

/-- Finitely many lifted positions up to the group. -/
theorem exists_finset_positions {Pos : Type} [Finite Pos] :
    ∃ E : Finset (π × Pos), ∀ p : π × Pos, ∃ g : π, (g * p.1, p.2) ∈ E := by
  classical
  have := Fintype.ofFinite Pos
  exact ⟨Finset.univ.image fun k => (1, k), fun p => ⟨p.1⁻¹, Finset.mem_image.2
    ⟨p.2, Finset.mem_univ _, by rw [inv_mul_cancel]⟩⟩⟩

end FinePattern

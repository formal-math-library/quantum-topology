/-
The quotient `L / q L` of a lattice and its image in `V / q L`.
-/
import Canon.Crystal.Lattice

/-!
# The quotient `L / q L` of a lattice

For a submodule `L` of a `ℚ(q)`-vector space `V` over the ring `A₀` of rational functions regular
at `q = 0`, the quotient `L / q L` is the quotient of `L` by the submodule of its elements lying
in `q L`.  The inclusion of `L` in `V` induces an injective map `Crystal.toAmbient L` from
`L / q L` to `V / q L`.  This file compares sets of classes in the two quotients, so that results
proved for classes in `V / q L` can be read in `L / q L`.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The natural map from `L / q L` to `V / q L`, induced by the inclusion of `L` in `V`. -/
noncomputable def toAmbient (L : Submodule regularAtZero V) :
    (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) →ₗ[regularAtZero]
      V ⧸ (RatFunc.X : RatFunc ℚ) • L :=
  Submodule.mapQ _ _ L.subtype le_rfl

@[simp]
theorem toAmbient_mk (L : Submodule regularAtZero V) (x : L) :
    toAmbient L (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x : V) :=
  rfl

theorem toAmbient_injective (L : Submodule regularAtZero V) :
    Function.Injective (toAmbient L) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro b hb
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [toAmbient_mk, Submodule.Quotient.mk_eq_zero] at hb
  rw [Submodule.Quotient.mk_eq_zero]
  exact hb

theorem toAmbient_eq_zero_iff {L : Submodule regularAtZero V}
    (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) :
    toAmbient L b = 0 ↔ b = 0 := by
  rw [← (toAmbient L).map_zero]
  exact (toAmbient_injective L).eq_iff

/-- Two elements of `L` have the same class in `L / q L` exactly when they have the same class
in `V / q L`. -/
theorem mk_eq_mk_iff {L : Submodule regularAtZero V} (x y : L) :
    (Submodule.Quotient.mk x :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk (x : V) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) =
        Submodule.Quotient.mk (y : V) := by
  rw [← toAmbient_mk, ← toAmbient_mk]
  exact (toAmbient_injective L).eq_iff.symm

/-- An element of `L` has class zero in `L / q L` exactly when it has class zero in `V / q L`. -/
theorem mk_eq_zero_iff {L : Submodule regularAtZero V} (x : L) :
    (Submodule.Quotient.mk x :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0 ↔
      (Submodule.Quotient.mk (x : V) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = 0 := by
  rw [← toAmbient_mk]
  exact (toAmbient_eq_zero_iff _).symm

/-- The class of `x` in `V / q L` is in the image of a set `B` of classes of `L / q L` exactly
when the class of `x` in `L / q L` is in `B`. -/
theorem mk_mem_image_toAmbient_iff {L : Submodule regularAtZero V}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))} (x : L) :
    (Submodule.Quotient.mk (x : V) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ toAmbient L '' B ↔
      Submodule.Quotient.mk x ∈ B := by
  rw [← toAmbient_mk]
  exact (toAmbient_injective L).mem_set_image

/-- Uniqueness of a representative in a set `S` of elements of `L`, read in `L / q L`: if every
member of the image of `B` in `V / q L` is the class of exactly one member of `S`, then every
member of `B` is the class of exactly one element of `L` lying in `S`. -/
theorem existsUnique_mk_eq_of_image_toAmbient {L : Submodule regularAtZero V} {S : Set V}
    (hS : ∀ G ∈ S, G ∈ L)
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : ∀ b ∈ toAmbient L '' B, ∃! G, G ∈ S ∧
      (Submodule.Quotient.mk G : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = b)
    {b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)} (hb : b ∈ B) :
    ∃! G : L, (G : V) ∈ S ∧ Submodule.Quotient.mk G = b := by
  obtain ⟨G, ⟨hGS, hGb⟩, hGu⟩ := h _ ⟨b, hb, rfl⟩
  refine ⟨⟨G, hS G hGS⟩, ⟨hGS, toAmbient_injective L ?_⟩, ?_⟩
  · rw [toAmbient_mk]
    exact hGb
  · rintro G' ⟨hG'S, hG'b⟩
    apply Subtype.ext
    refine hGu _ ⟨hG'S, ?_⟩
    rw [← hG'b, toAmbient_mk]

variable [Module ℚ V]

/-- A set of classes of `L / q L` is linearly independent over `ℚ` exactly when its image in
`V / q L` is. -/
theorem linearIndependent_image_toAmbient_iff {L : Submodule regularAtZero V}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))} :
    LinearIndependent ℚ
        (fun b : toAmbient L '' B => (b : V ⧸ (RatFunc.X : RatFunc ℚ) • L)) ↔
      LinearIndependent ℚ
        (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) := by
  have hinj := toAmbient_injective L
  constructor
  · intro h
    have h1 : LinearIndepOn ℚ (toAmbient L) B := (linearIndepOn_iff_image hinj.injOn).mpr h
    exact LinearIndependent.of_comp ((toAmbient L).restrictScalars ℚ) h1
  · intro h
    have h1 : LinearIndepOn ℚ (toAmbient L) B :=
      h.map' ((toAmbient L).restrictScalars ℚ) (LinearMap.ker_eq_bot.mpr hinj)
    exact (linearIndepOn_iff_image hinj.injOn).mp h1

/-- A set of classes spans `L / q L` over `ℚ` exactly when the class in `V / q L` of every
element of `L` is in the span of its image. -/
theorem span_eq_top_iff_forall_mk_mem_span {L : Submodule regularAtZero V}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))} :
    Submodule.span ℚ B = ⊤ ↔
      ∀ x ∈ L, (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈
        Submodule.span ℚ (toAmbient L '' B) := by
  have hinj := toAmbient_injective L
  have h2 : toAmbient L '' B = ((toAmbient L).restrictScalars ℚ) '' B := rfl
  constructor
  · intro h x hx
    have h1 : (Submodule.Quotient.mk (⟨x, hx⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ∈ Submodule.span ℚ B := by
      rw [h]; trivial
    have h3 := Submodule.mem_map_of_mem (f := (toAmbient L).restrictScalars ℚ) h1
    rw [Submodule.map_span] at h3
    exact h3
  · intro h
    rw [eq_top_iff]
    intro b _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have h1 := h x x.2
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨c, hc, hcx⟩ := h1
    have h3 : c = Submodule.Quotient.mk x := hinj hcx
    rwa [h3] at hc

end Crystal

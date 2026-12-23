import Canon.Lemmas.ComplementaryLemmas.KacMoody.FunctionTensor
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Groups of points over commutative rings

A group with a ring of `ℚ`-valued functions that is compatible with products and inverses has groups
of points over all commutative rings: the homomorphisms from the ring of functions that are
supported on one of certain subsets of the group.
-/

open ComplementaryLemmas.FunctionTensor TensorProduct

noncomputable section

universe v

namespace ComplementaryLemmas.KacMoodyGroup

/-- A group with a ring of functions and with subsets, its pieces. The values of functions at
products and inverses of elements of the pieces are given by functions. -/
structure FunctionGroup (G W : Type*) [Group G] where
  /-- The ring of functions. -/
  functions : Subring (G → ℚ)
  /-- The pieces. -/
  piece : W → Set G
  exists_mem (g : G) : ∃ w, g ∈ piece w
  one_mem (w : W) : 1 ∈ piece w
  exists_mul_mem (w w' : W) : ∃ w'', ∀ g ∈ piece w, ∀ h ∈ piece w', g * h ∈ piece w''
  exists_inv_mem (w : W) : ∃ w', ∀ g ∈ piece w, g⁻¹ ∈ piece w'
  exists_int (f : functions) : ∃ n : ℤ, f.1 1 = n
  exists_mul (f : functions) (w w' : W) : ∃ t : functions ⊗[ℤ] functions,
    ∀ g ∈ piece w, ∀ h ∈ piece w', evalPair functions functions g h t = f.1 (g * h)
  exists_inv (f : functions) (w : W) : ∃ f' : functions, ∀ g ∈ piece w, f'.1 g = f.1 g⁻¹

/-- A homomorphism that kills the kernel of another one factors through the image of the latter. -/
lemma exists_comp_rangeRestrict {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    (θ : A →+* B) {χ : A →+* R} (h : ∀ a, θ a = 0 → χ a = 0) :
    ∃ φ : θ.range →+* R, ∀ a, φ (θ.rangeRestrict a) = χ a := by
  have hs := θ.rangeRestrict_surjective
  exact ⟨θ.rangeRestrict.liftOfSurjective hs ⟨χ, fun a ha ↦ h a (congrArg Subtype.val ha)⟩,
    fun a ↦ RingHom.liftOfRightInverse_comp_apply _ _ _ _ a⟩

/-- Homomorphisms from two rings of functions, as homomorphisms from a ring of functions of two
variables. -/
lemma exists_prod {Z Z' R : Type*} [CommRing R] {C : Subring (Z → ℚ)} {C' : Subring (Z' → ℚ)}
    (φ : C →+* R) (φ' : C' →+* R) : ∃ (K : Subring (Z × Z' → ℚ)) (ψ : K →+* R),
      (∀ c : C, ∃ h : c.1 ∘ Prod.fst ∈ K, ψ ⟨_, h⟩ = φ c) ∧
        ∀ c : C', ∃ h : c.1 ∘ Prod.snd ∈ K, ψ ⟨_, h⟩ = φ' c := by
  let θ : C ⊗[ℤ] C' →+* (Z × Z' → ℚ) := RingHom.pi fun p ↦ evalPair C C' p.1 p.2
  obtain ⟨ψ, hψ⟩ := exists_comp_rangeRestrict θ
    (χ := (Algebra.TensorProduct.productMap φ.toIntAlgHom φ'.toIntAlgHom).toRingHom) fun t ht ↦ by
      rw [eq_zero_of_evalPair fun z z' ↦ congrFun ht (z, z'), map_zero]
  refine ⟨θ.range, ψ, fun c ↦ ?_, fun c ↦ ?_⟩
  · have h : θ (c ⊗ₜ 1) = c.1 ∘ Prod.fst := funext fun p ↦ (evalPair_tmul _ _ _ _).trans (mul_one _)
    refine ⟨⟨_, h⟩, (congrArg ψ (Subtype.ext h.symm)).trans ((hψ (c ⊗ₜ 1)).trans ?_)⟩
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (φ c * ·) (map_one φ')).trans (mul_one _))
  · have h : θ (1 ⊗ₜ c) = c.1 ∘ Prod.snd := funext fun p ↦ (evalPair_tmul _ _ _ _).trans (one_mul _)
    refine ⟨⟨_, h⟩, (congrArg ψ (Subtype.ext h.symm)).trans ((hψ (1 ⊗ₜ c)).trans ?_)⟩
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * φ' c) (map_one φ)).trans (one_mul _))

namespace FunctionGroup

variable {G : Type v} {W : Type*} [Group G] (F : FunctionGroup G W) {R : Type*} [CommRing R]

/-- A point over a ring: a homomorphism from the ring of functions that is supported on a piece. -/
def Point (R : Type*) [CommRing R] : Type _ :=
  {χ : F.functions →+* R // ∃ w, ∀ f : F.functions, (∀ g ∈ F.piece w, f.1 g = 0) → χ f = 0}

/-- A homomorphism from a ring of functions on a set carries a map from this set to a piece of the
group to a point. -/
structure Induces {Z : Type*} {C : Subring (Z → ℚ)} (φ : C →+* R) (a : Z → G) (χ : F.Point R) :
    Prop where
  exists_mem : ∃ w, ∀ z, a z ∈ F.piece w
  map_eq (f : F.functions) : ∃ h : f.1 ∘ a ∈ C, φ ⟨f.1 ∘ a, h⟩ = χ.1 f

variable {F} {Z : Type v} {C : Subring (Z → ℚ)} {φ : C →+* R} {a b : Z → G} {χ ψ : F.Point R}

/-- The point is determined by the map. -/
lemma Induces.eq (h : F.Induces φ a χ) (h' : F.Induces φ a ψ) : χ = ψ :=
  Subtype.ext (RingHom.ext fun f ↦ (h.map_eq f).choose_spec.symm.trans (h'.map_eq f).choose_spec)

/-- Every point that is supported on a subset of a piece comes from the inclusion of this subset. -/
lemma exists_induces {S : Set G} (hS : ∃ w, S ⊆ F.piece w)
    (h : ∀ f : F.functions, (∀ g ∈ S, f.1 g = 0) → χ.1 f = 0) :
    ∃ (C : Subring (S → ℚ)) (φ : C →+* R), F.Induces φ Subtype.val χ := by
  let θ : F.functions →+* (S → ℚ) :=
    RingHom.pi fun s ↦ (Pi.evalRingHom _ s.1).comp F.functions.subtype
  obtain ⟨φ, hφ⟩ := exists_comp_rangeRestrict θ (χ := χ.1) fun f hf ↦
    h f fun g hg ↦ congrFun hf ⟨g, hg⟩
  exact ⟨θ.range, φ, hS.imp fun _ h z ↦ h z.2, fun f ↦ ⟨⟨f, rfl⟩, hφ f⟩⟩

variable (χ) in
/-- Every point comes from the inclusion of a piece. -/
lemma exists_induces_piece : ∃ w, ∃ (C : Subring (F.piece w → ℚ)) (φ : C →+* R),
    F.Induces φ Subtype.val χ :=
  χ.2.imp fun _ hw ↦ exists_induces ⟨_, subset_rfl⟩ hw

/-- A further point, together with all points that come from a given homomorphism. -/
lemma exists_induces_prod {Z' : Type v} {C' : Subring (Z' → ℚ)} (hχ : F.Induces φ a χ)
    (φ' : C' →+* R) : ∃ (K : Subring (Z × Z' → ℚ)) (ψ : K →+* R), F.Induces ψ (a ∘ Prod.fst) χ ∧
      ∀ b χ', F.Induces φ' b χ' → F.Induces ψ (b ∘ Prod.snd) χ' := by
  obtain ⟨K, ψ, h1, h2⟩ := exists_prod φ φ'
  refine ⟨K, ψ, ⟨hχ.exists_mem.imp fun _ h z ↦ h z.1, fun f ↦ ?_⟩,
    fun b χ' h ↦ ⟨h.exists_mem.imp fun _ h z ↦ h z.2, fun f ↦ ?_⟩⟩
  · obtain ⟨h, hf⟩ := hχ.map_eq f
    obtain ⟨h', hf'⟩ := h1 ⟨_, h⟩
    exact ⟨h', hf'.trans hf⟩
  · obtain ⟨h, hf⟩ := h.map_eq f
    obtain ⟨h', hf'⟩ := h2 ⟨_, h⟩
    exact ⟨h', hf'.trans hf⟩

variable (F) in
/-- Two pieces lie in a third one. -/
lemma exists_subset (w w' : W) : ∃ u, F.piece w ⊆ F.piece u ∧ F.piece w' ⊆ F.piece u := by
  obtain ⟨u, hu⟩ := F.exists_mul_mem w w'
  exact ⟨u, fun g hg ↦ mul_one g ▸ hu g hg 1 (F.one_mem w'),
    fun g hg ↦ one_mul g ▸ hu 1 (F.one_mem w) g hg⟩

/-- The values of functions of two variables at two points. -/
lemma Induces.evalPair_mem (hχ : F.Induces φ a χ) (hψ : F.Induces φ b ψ)
    (t : F.functions ⊗[ℤ] F.functions) :
    ∃ h : (fun z ↦ evalPair F.functions F.functions (a z) (b z) t) ∈ C,
      φ ⟨_, h⟩ = Algebra.TensorProduct.productMap χ.1.toIntAlgHom ψ.1.toIntAlgHom t := by
  have hcongr {x y : Z → ℚ} {r s : R} (hx : x = y) (hr : r = s) (h : ∃ h : y ∈ C, φ ⟨y, h⟩ = s) :
      ∃ h : x ∈ C, φ ⟨x, h⟩ = r := by rwa [hx, hr]
  induction t with
  | zero => exact hcongr (funext fun _ ↦ map_zero _) (map_zero _) ⟨zero_mem C, map_zero φ⟩
  | tmul f f' =>
    obtain ⟨h, hf⟩ := hχ.map_eq f
    obtain ⟨h', hf'⟩ := hψ.map_eq f'
    exact hcongr (funext fun _ ↦ evalPair_tmul _ _ _ _)
      (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _)
      ⟨mul_mem h h', (map_mul φ ⟨_, h⟩ ⟨_, h'⟩).trans (congrArg₂ (· * ·) hf hf')⟩
  | add t t' ht ht' =>
    obtain ⟨h, hf⟩ := ht
    obtain ⟨h', hf'⟩ := ht'
    exact hcongr (funext fun _ ↦ map_add _ _ _) (map_add _ _ _)
      ⟨add_mem h h', (map_add φ ⟨_, h⟩ ⟨_, h'⟩).trans (congrArg₂ (· + ·) hf hf')⟩

variable (χ ψ) in
/-- The product of two points. -/
theorem exists_mulPoint : ∃ ρ : F.Point R, ∀ {Z : Type v} {C : Subring (Z → ℚ)} {φ : C →+* R}
    {a b : Z → G}, F.Induces φ a χ → F.Induces φ b ψ → F.Induces φ (fun z ↦ a z * b z) ρ := by
  obtain ⟨w, hw⟩ := χ.2
  obtain ⟨w', hw'⟩ := ψ.2
  obtain ⟨w'', hw''⟩ := F.exists_mul_mem w w'
  obtain ⟨C₁, φ₁, h₁⟩ := exists_induces ⟨w, subset_rfl⟩ hw
  obtain ⟨C₂, φ₂, h₂⟩ := exists_induces ⟨w', subset_rfl⟩ hw'
  obtain ⟨K, κ, h3, h4⟩ := exists_induces_prod h₁ φ₂
  have h4 := h4 _ _ h₂
  let m : F.functions →+* (F.piece w × F.piece w' → ℚ) :=
    RingHom.pi fun z ↦ (Pi.evalRingHom _ (z.1.1 * z.2.1)).comp F.functions.subtype
  have hm (f : F.functions) : m f ∈ K := by
    obtain ⟨t, ht⟩ := F.exists_mul f w w'
    refine (congrArg (· ∈ K) (funext fun z ↦ ?_)).mp (h3.evalPair_mem h4 t).choose
    exact ht _ z.1.2 _ z.2.2
  refine ⟨⟨κ.comp (m.codRestrict K hm), w'', fun f hf ↦ ?_⟩, fun {Z C φ a b} ha hb ↦ ?_⟩
  · refine (congrArg κ (Subtype.ext (funext fun z ↦ ?_))).trans (map_zero κ)
    exact hf _ (hw'' _ z.1.2 _ z.2.2)
  · obtain ⟨v, hv⟩ := ha.exists_mem
    obtain ⟨v', hv'⟩ := hb.exists_mem
    obtain ⟨v'', hv''⟩ := F.exists_mul_mem v v'
    refine ⟨⟨v'', fun z ↦ hv'' _ (hv z) _ (hv' z)⟩, fun f ↦ ?_⟩
    obtain ⟨u, hwu, hvu⟩ := F.exists_subset w v
    obtain ⟨u', hwu', hvu'⟩ := F.exists_subset w' v'
    obtain ⟨t, ht⟩ := F.exists_mul f u u'
    obtain ⟨h5, h6⟩ := ha.evalPair_mem hb t
    obtain ⟨h7, h8⟩ := h3.evalPair_mem h4 t
    have h9 : (fun z ↦ evalPair F.functions F.functions (a z) (b z) t) = f.1 ∘ fun z ↦ a z * b z :=
      funext fun z ↦ ht _ (hvu (hv z)) _ (hvu' (hv' z))
    refine ⟨h9 ▸ h5, (congrArg φ (Subtype.ext h9.symm)).trans (h6.trans (h8.symm.trans ?_))⟩
    exact congrArg κ (Subtype.ext (funext fun z ↦ ht _ (hwu z.1.2) _ (hwu' z.2.2)))

variable (F R) in
/-- The identity point. -/
theorem exists_onePoint : ∃ ρ : F.Point R, ∀ {Z : Type v} {C : Subring (Z → ℚ)} (φ : C →+* R),
    F.Induces φ (fun _ ↦ 1) ρ := by
  choose n hn using F.exists_int
  obtain ⟨w, hw⟩ := F.exists_mem 1
  let e : F.functions →+* R := (Int.castRingHom R).comp
    { toFun := n
      map_one' := Int.cast_injective (α := ℚ) (by rw [← hn]; exact Int.cast_one.symm)
      map_mul' f f' := Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, ← hn, ← hn, ← hn]; rfl)
      map_zero' := Int.cast_injective (α := ℚ) (by rw [← hn]; exact Int.cast_zero.symm)
      map_add' f f' := Int.cast_injective (α := ℚ) (by rw [Int.cast_add, ← hn, ← hn, ← hn]; rfl) }
  refine ⟨⟨e, w, fun f hf ↦ ?_⟩, fun {Z C} φ ↦ ⟨⟨w, fun _ ↦ hw⟩, fun f ↦ ?_⟩⟩
  · have h : n f = 0 := Int.cast_injective (α := ℚ) (by rw [← hn, hf 1 hw, Int.cast_zero])
    exact (congrArg (Int.cast : ℤ → R) h).trans Int.cast_zero
  · have h : ((n f : C) : Z → ℚ) = f.1 ∘ fun _ ↦ 1 := funext fun z ↦ (hn f).symm
    exact ⟨h ▸ (n f : C).2, (congrArg φ (Subtype.ext h.symm)).trans (map_intCast φ (n f))⟩

variable (χ) in
/-- The inverse of a point. -/
theorem exists_invPoint : ∃ ρ : F.Point R, ∀ {Z : Type v} {C : Subring (Z → ℚ)} {φ : C →+* R}
    {a : Z → G}, F.Induces φ a χ → F.Induces φ (fun z ↦ (a z)⁻¹) ρ := by
  obtain ⟨w, hw⟩ := χ.2
  obtain ⟨w', hw'⟩ := F.exists_inv_mem w
  obtain ⟨K, κ, hK⟩ := exists_induces ⟨w, subset_rfl⟩ hw
  let m : F.functions →+* (F.piece w → ℚ) :=
    RingHom.pi fun z ↦ (Pi.evalRingHom _ z.1⁻¹).comp F.functions.subtype
  have hm (f : F.functions) : m f ∈ K := by
    obtain ⟨f', hf'⟩ := F.exists_inv f w
    exact (congrArg (· ∈ K) (funext fun z ↦ hf' _ z.2)).mp (hK.map_eq f').choose
  refine ⟨⟨κ.comp (m.codRestrict K hm), w', fun f hf ↦ ?_⟩, fun {Z C φ a} ha ↦ ?_⟩
  · exact (congrArg κ (Subtype.ext (funext fun z ↦ hf _ (hw' _ z.2)))).trans (map_zero κ)
  · obtain ⟨v, hv⟩ := ha.exists_mem
    obtain ⟨v', hv'⟩ := F.exists_inv_mem v
    refine ⟨⟨v', fun z ↦ hv' _ (hv z)⟩, fun f ↦ ?_⟩
    obtain ⟨u, hwu, hvu⟩ := F.exists_subset w v
    obtain ⟨f', hf'⟩ := F.exists_inv f u
    obtain ⟨h5, h6⟩ := ha.map_eq f'
    obtain ⟨h7, h8⟩ := hK.map_eq f'
    have h9 : f'.1 ∘ a = f.1 ∘ fun z ↦ (a z)⁻¹ := funext fun z ↦ hf' _ (hvu (hv z))
    refine ⟨h9 ▸ h5, (congrArg φ (Subtype.ext h9.symm)).trans (h6.trans (h8.symm.trans ?_))⟩
    exact congrArg κ (Subtype.ext (funext fun z ↦ hf' _ (hwu z.2)))

instance : Mul (F.Point R) := ⟨fun χ ψ ↦ (exists_mulPoint χ ψ).choose⟩

instance : One (F.Point R) := ⟨(F.exists_onePoint R).choose⟩

instance : Inv (F.Point R) := ⟨fun χ ↦ (exists_invPoint χ).choose⟩

/-- The product of points is induced by the product of maps. -/
lemma Induces.mul (h : F.Induces φ a χ) (h' : F.Induces φ b ψ) :
    F.Induces φ (fun z ↦ a z * b z) (χ * ψ) := (exists_mulPoint χ ψ).choose_spec h h'

/-- The inverse of a point is induced by the inverse of a map. -/
lemma Induces.inv (h : F.Induces φ a χ) : F.Induces φ (fun z ↦ (a z)⁻¹) χ⁻¹ :=
  (exists_invPoint χ).choose_spec h

variable (F φ) in
/-- The identity is induced by a constant map. -/
lemma induces_one : F.Induces φ (fun _ ↦ 1) 1 := (F.exists_onePoint R).choose_spec φ

/-- The points over a ring form a group. -/
instance : Group (F.Point R) := .ofLeftAxioms
  (fun χ ψ ω ↦ by
    obtain ⟨w₁, C₁, φ₁, h₁⟩ := exists_induces_piece χ
    obtain ⟨w₂, C₂, φ₂, h₂⟩ := exists_induces_piece ψ
    obtain ⟨w₃, C₃, φ₃, h₃⟩ := exists_induces_piece ω
    obtain ⟨C₄, φ₄, h4, h5⟩ := exists_induces_prod h₂ φ₃
    obtain ⟨C₅, φ₅, h6, h7⟩ := exists_induces_prod h₁ φ₄
    have h8 := (h6.mul (h7 _ _ h4)).mul (h7 _ _ (h5 _ _ h₃))
    have h9 := h6.mul ((h7 _ _ h4).mul (h7 _ _ (h5 _ _ h₃)))
    simp only [mul_assoc] at h8
    exact h8.eq h9)
  (fun χ ↦ by
    obtain ⟨w, C, φ, h⟩ := exists_induces_piece χ
    have h1 := (F.induces_one φ).mul h
    simp only [one_mul] at h1
    exact h1.eq h)
  (fun χ ↦ by
    obtain ⟨w, C, φ, h⟩ := exists_induces_piece χ
    have h1 := h.inv.mul h
    simp only [inv_mul_cancel] at h1
    exact h1.eq (F.induces_one φ))

/-- For two points that are supported on subsets of pieces there are maps that induce both. -/
lemma exists_induces_pair {S T : Set G} (hS : ∃ w, S ⊆ F.piece w) (hT : ∃ w, T ⊆ F.piece w)
    (hχ : ∀ f : F.functions, (∀ g ∈ S, f.1 g = 0) → χ.1 f = 0)
    (hψ : ∀ f : F.functions, (∀ g ∈ T, f.1 g = 0) → ψ.1 f = 0) :
    ∃ (K : Subring (S × T → ℚ)) (κ : K →+* R),
      F.Induces κ (fun z ↦ z.1) χ ∧ F.Induces κ (fun z ↦ z.2) ψ := by
  obtain ⟨C, φ, h⟩ := exists_induces hS hχ
  obtain ⟨C', φ', h'⟩ := exists_induces hT hψ
  obtain ⟨K, κ, h1, h2⟩ := exists_induces_prod h φ'
  exact ⟨K, κ, h1, h2 _ _ h'⟩

/-- A point that is induced by a map vanishes at a function that vanishes on the image. -/
lemma Induces.apply_eq_zero (h : F.Induces φ a χ) {f : F.functions} (hf : ∀ z, f.1 (a z) = 0) :
    χ.1 f = 0 := by
  obtain ⟨h1, h2⟩ := h.map_eq f
  exact h2.symm.trans ((congrArg φ (Subtype.ext (funext hf))).trans (map_zero φ))

variable (F R) in
/-- The points that are supported on a subgroup, if it lies in a piece. -/
def points (H : Subgroup G) (hH : ∃ w, (H : Set G) ⊆ F.piece w) : Subgroup (F.Point R) where
  carrier := {χ | ∀ f : F.functions, (∀ g ∈ H, f.1 g = 0) → χ.1 f = 0}
  one_mem' f hf := by
    obtain ⟨w, C, φ, -⟩ := exists_induces_piece (1 : F.Point R)
    exact (F.induces_one φ).apply_eq_zero fun _ ↦ hf 1 H.one_mem
  mul_mem' {χ ψ} hχ hψ f hf := by
    obtain ⟨K, κ, h, h'⟩ := exists_induces_pair hH hH hχ hψ
    exact (h.mul h').apply_eq_zero fun z ↦ hf _ (mul_mem z.1.2 z.2.2)
  inv_mem' {χ} hχ f hf := by
    obtain ⟨K, κ, h⟩ := exists_induces hH hχ
    exact h.inv.apply_eq_zero fun z ↦ hf _ (inv_mem z.2)

variable {S : Type*} [CommRing S] (ρ : R →+* S)

/-- The image of a point under a homomorphism of rings. -/
def Point.map (χ : F.Point R) : F.Point S :=
  ⟨ρ.comp χ.1, χ.2.imp fun _ h f hf ↦ (congrArg ρ (h f hf)).trans (map_zero ρ)⟩

/-- Homomorphisms of rings are compatible with the points that maps induce. -/
lemma Induces.map (h : F.Induces φ a χ) : F.Induces (ρ.comp φ) a (χ.map ρ) where
  exists_mem := h.exists_mem
  map_eq f := (h.map_eq f).imp fun _ h ↦ congrArg ρ h

variable (F) in
/-- The homomorphism of groups of points that belongs to a homomorphism of rings. -/
def mapPoint : F.Point R →* F.Point S where
  toFun := Point.map ρ
  map_one' := by
    obtain ⟨w, C, φ, -⟩ := exists_induces_piece (1 : F.Point R)
    exact ((F.induces_one φ).map ρ).eq (F.induces_one _)
  map_mul' χ ψ := by
    obtain ⟨w, hw⟩ := χ.2
    obtain ⟨w', hw'⟩ := ψ.2
    obtain ⟨K, κ, h, h'⟩ := exists_induces_pair ⟨w, subset_rfl⟩ ⟨w', subset_rfl⟩ hw hw'
    exact ((h.mul h').map ρ).eq ((h.map ρ).mul (h'.map ρ))

/-- The element of a group as a point over the rational numbers. -/
def ofElement (ι : ℚ →+* R) (g : G) : F.Point R :=
  ⟨ι.comp ((Pi.evalRingHom _ g).comp F.functions.subtype), (F.exists_mem g).imp fun _ h _ hf ↦
    (congrArg ι (hf g h)).trans (map_zero ι)⟩

/-- The elements of a group are induced by constant maps. -/
lemma induces_ofElement (ι : ℚ →+* R) (g : G) :
    F.Induces (ι.comp ((Pi.evalRingHom _ PUnit.unit).comp
      (⊤ : Subring (PUnit.{v + 1} → ℚ)).subtype)) (fun _ ↦ g) (ofElement ι g) where
  exists_mem := (F.exists_mem g).imp fun _ h _ ↦ h
  map_eq _ := ⟨trivial, rfl⟩

variable (F) in
/-- The homomorphism from the group to the points over an algebra over the rational numbers. -/
def ofGroup (ι : ℚ →+* R) : G →* F.Point R :=
  .mk' (ofElement ι) fun g h ↦ (induces_ofElement ι (g * h)).eq
    ((induces_ofElement ι g).mul (induces_ofElement ι h))

end FunctionGroup

end ComplementaryLemmas.KacMoodyGroup

import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum.Witnesses.GradedLines

/-!
# The state spaces of the sphere and of the torus for graded lines

For the lines graded by a finite abelian group `Γ`, the state space of the sphere is a line, and the
state space of the torus has dimension `|Γ| ^ 2`.
-/

noncomputable section

namespace GradedTuraevViro.GradedLines

open CategoryTheory MonoidalCategory SkeletalVecG
open scoped SkeletalVecG TensorProduct DirectSum

/-! ### The sphere -/

/-- The sphere cut into two discs by a circle through one vertex. -/
def sphere : SurfaceSkeleton Unit where
  Line := Unit
  Vertex := Unit
  faces := 2
  label _ := ()
  word _ := [((), true), ((), false)]

instance (ν : sphere.Vertex) : NeZero (sphere.word ν).length := ⟨two_ne_zero⟩

theorem fin_two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem sphere_face_injective : Function.Injective sphere.face := fun a b h => by
  have h1 : ∀ a b : Unit × Bool, (∃ x : sphere.LineEnd, sphere.letter x = a ∧
      sphere.letter ⟨x.1, finRotate _ x.2⟩ = (b.1, !b.2)) → a = b := by
    rintro a ⟨⟨⟩, b⟩ ⟨⟨ν, i⟩, h₁, h₂⟩
    obtain rfl | rfl := fin_two_cases i
    · rw [← h₁]
      have h3 : ((), false) = ((), !b) := h₂
      cases b
      · cases h3
      · rfl
    · rw [← h₁]
      have h3 : ((), true) = ((), !b) := h₂
      cases b
      · rfl
      · cases h3
  exact congrArg (Quot.lift id h1) h

theorem sphere_isFine : sphere.IsFine := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ h
    obtain rfl | rfl := fin_two_cases i <;> obtain rfl | rfl := fin_two_cases j
    exacts [rfl, Bool.noConfusion (congrArg Prod.snd h), Bool.noConfusion (congrArg Prod.snd h),
      rfl]
  · rintro ⟨⟨⟩, _ | _⟩
    exacts [⟨⟨(), (1 : Fin 2)⟩, rfl⟩, ⟨⟨(), (0 : Fin 2)⟩, rfl⟩]
  · have h : Function.Bijective sphere.face := ⟨sphere_face_injective, Quot.mk_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ h)]
    exact (Nat.card_eq_fintype_card (α := Unit × Bool)).symm

variable {Γ : Type} [AddCommGroup Γ] {k : Type} [Field k]

theorem wordSum_cylinder {S : SurfaceSkeleton Unit} [∀ ν, NeZero (S.word ν).length]
    (hS : S.IsFine) (c : S.CylinderSheet → Γ) (e : S.Line) :
    wordSum c ((S.cylinder hS).edgeWord e) = c (S.wall e true) - c (S.wall e false) +
      (c (.inr (S.face (e, true))) - c (.inr (S.face (e, false)))) := by
  have h : (S.cylinder hS).edgeWord e = _ :=
    SurfaceSkeleton.dartWord_equator_neg (hS.letter_lineEnd (e, true))
  rw [h]
  simp only [wordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cond_true,
    cond_false]
  abel

theorem extensionCount_sphere (c₀ c₁ : sphere.Line → Γ) :
    extensionCount (sphere.cylinder sphere_isFine) c₀ c₁ = Nat.card Γ := by
  classical
  have hw : ∀ (c : sphere.CylinderSheet → Γ) (e : sphere.Line),
      wordSum c ((sphere.cylinder sphere_isFine).edgeWord e) =
        c (sphere.wall e true) - c (sphere.wall e false) +
          (c (.inr (sphere.face (e, true))) - c (.inr (sphere.face (e, false)))) :=
    wordSum_cylinder sphere_isFine
  refine Nat.card_congr (Equiv.ofBijective (fun c => c.1 (.inr (sphere.face ((), false)))) ⟨?_, ?_⟩)
  · rintro ⟨c, ⟨h₀, h₁⟩, h⟩ ⟨c', ⟨h₀', h₁'⟩, h'⟩ hc
    have h2 : ∀ b, c (sphere.wall () b) = c' (sphere.wall () b) := fun b => by
      cases b
      · exact (congrFun h₀ ()).trans (congrFun h₀' ()).symm
      · exact (congrFun h₁ ()).trans (congrFun h₁' ()).symm
    have h3 := ((hw c ()).symm.trans (h ())).trans ((hw c' ()).symm.trans (h' ())).symm
    rw [h2, h2, add_right_inj,
      show c (.inr (sphere.face ((), false))) = c' (.inr (sphere.face ((), false))) from hc,
      sub_left_inj] at h3
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨⟨⟩, b⟩ | ⟨⟨⟩, _ | _⟩ := x
    exacts [h2 b, hc, h3]
  · intro y
    have hf : sphere.face ((), false) ≠ sphere.face ((), true) :=
      fun h => Bool.noConfusion (congrArg Prod.snd (sphere_face_injective h))
    refine ⟨⟨Sum.elim (fun a => cond a.2 (c₁ a.1) (c₀ a.1)) fun f =>
      if f = sphere.face ((), true) then y + (c₀ () - c₁ ()) else y, ⟨rfl, rfl⟩, fun e => ?_⟩, ?_⟩
    · refine (hw _ e).trans ?_
      change c₁ () - c₀ () + ((if sphere.face ((), true) = sphere.face ((), true) then
        y + (c₀ () - c₁ ()) else y) - (if sphere.face ((), false) = sphere.face ((), true) then
        y + (c₀ () - c₁ ()) else y)) = 0
      rw [if_pos rfl, if_neg hf]
      abel
    · exact if_neg hf

theorem wordSum_sphere (c : sphere.Line → Γ) (β : sphere.Vertex) :
    wordSum c (sphere.word β) = 0 := by
  change c () + (-c () + 0) = 0
  rw [add_zero, add_neg_cancel]

variable [Finite Γ]

/-- The colouring of the sphere with a given colour. -/
def sphereColoring (k : Type) [Field k] (g : Γ) : labelColoring (grading Γ k) sphere.label :=
  ⟨fun _ => g, fun _ => rfl⟩

open scoped Classical in
/-- The basis vector of `H(S²)` for a colour. -/
def sphereVector (k : Type) [Field k] (c : labelColoring (grading Γ k) sphere.label) :
    preStateSpace (grading Γ k) sphere :=
  DirectSum.lof k _ (fun c : labelColoring (grading Γ k) sphere.label =>
    boundarySpace (grading Γ k) sphere c.1) c (ones k (wordSum_sphere c.1))

theorem sum_sphereVector_ne_zero : ∑ᶠ c, sphereVector (Γ := Γ) k c ≠ 0 := fun h => by
  classical
  have := Fintype.ofFinite (labelColoring (grading Γ k) sphere.label)
  let c₀ := sphereColoring k (0 : Γ)
  have h1 := congrArg (DirectSum.component k _ (fun c : labelColoring (grading Γ k)
    sphere.label => boundarySpace (grading Γ k) sphere c.1) c₀) h
  rw [finsum_eq_sum_of_fintype, map_sum, map_zero, Finset.sum_eq_single c₀, sphereVector,
    DirectSum.component.lof_self] at h1
  · exact ones_ne_zero _ h1
  · intro c _ hc
    rw [sphereVector, DirectSum.component.of, dif_neg hc]
  · exact fun h => absurd (Finset.mem_univ _) h

section Sphere

variable [CharZero k]
  (db : ∀ c : sphere.CylinderSheet → Γ, ∀ e, EdgeDualBases (grading Γ k) c
    ((sphere.cylinder sphere_isFine).edgeWord e))
  (d : ∀ c : labelColoring (grading Γ k) sphere.label, ∀ β,
    EdgeDualBases (grading Γ k) c.1 (sphere.word β))

/-- The map of the cylinder over the sphere sends the basis vector of each colour to the average of
those of all colours. -/
theorem linearMap_sphereVector (c₀ : labelColoring (grading Γ k) sphere.label) :
    (sphere.cylinder sphere_isFine).linearMap (grading Γ k) (evaluation Γ k) db d d
      (sphereVector k c₀) = (Nat.card Γ : k)⁻¹ • ∑ᶠ c, sphereVector k c := by
  have := Fintype.ofFinite (labelColoring (grading Γ k) sphere.label)
  have h : (Nat.card Γ : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [sphereVector, linearMap_lof, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [coloredMap_ones _ _ _ _ _ _ (wordSum_sphere c₀.1) (wordSum_sphere c₁.1), map_smul,
    extensionCount_sphere, sphereVector]
  congr 1
  change (Nat.card Γ : k) ^ 2 * (Nat.card Γ : k) ^ (-4 : ℤ) * Nat.card Γ = (Nat.card Γ : k)⁻¹
  field_simp

/-- The state space of the sphere is spanned by the sum of the basis vectors of all colours. -/
theorem stateSpace_sphere : stateSpace (grading Γ k) sphere sphere_isFine (evaluation Γ k) db d =
    Submodule.span k {∑ᶠ c, sphereVector k c} := by
  classical
  have h : (Nat.card Γ : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | of c x =>
      obtain ⟨t, rfl⟩ := exists_eq_smul_ones (wordSum_sphere c.1) x
      refine ⟨t * (Nat.card Γ : k)⁻¹, ?_⟩
      rw [← smul_smul, ← linearMap_sphereVector db d c, ← map_smul, sphereVector, ← map_smul]
      rfl
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s + t, by rw [map_add, ← hs, ← ht, add_smul]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨(Nat.card Γ : k) • sphereVector k (sphereColoring k (0 : Γ)), ?_⟩
    rw [map_smul, linearMap_sphereVector db d, smul_smul, mul_inv_cancel₀ h, one_smul]

omit [Finite Γ] [CharZero k] [AddCommGroup Γ] in
theorem smul_left_injective_of_ne_zero {V : Type*} [AddCommMonoid V] [Module k V] {v : V}
    (hv : v ≠ 0) : Function.Injective fun t : k => t • v := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  exact smul_left_injective k hv

omit [Finite Γ] [CharZero k] [AddCommGroup Γ] in
theorem finrank_span_singleton_of_ne_zero {V : Type*} [AddCommMonoid V] [Module k V] {v : V}
    (hv : v ≠ 0) : Module.finrank k (Submodule.span k {v}) = 1 := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  exact finrank_span_singleton hv

theorem finrank_stateSpace_sphere : Module.finrank k
    (stateSpace (grading Γ k) sphere sphere_isFine (evaluation Γ k) db d) = 1 := by
  rw [stateSpace_sphere]
  exact finrank_span_singleton_of_ne_zero sum_sphereVector_ne_zero

end Sphere

/-! ### The torus -/

/-- The torus cut into a square by two circles through one vertex. -/
def torus : SurfaceSkeleton Unit where
  Line := Bool
  Vertex := Unit
  faces := 1
  label _ := ()
  word _ := [(true, true), (false, true), (true, false), (false, false)]

instance (ν : torus.Vertex) : NeZero (torus.word ν).length := ⟨four_ne_zero⟩

theorem torus_face_eq (a b : torus.Line × Bool) : torus.face a = torus.face b := by
  have h : ∀ i : Fin 4, torus.face (torus.letter ⟨(), i⟩) =
      torus.face ((torus.letter ⟨(), finRotate 4 i⟩).1, !(torus.letter ⟨(), finRotate 4 i⟩).2) :=
    fun i => Quot.sound ⟨⟨(), i⟩, rfl, by rw [Bool.not_not]; rfl⟩
  have h0 : torus.face (true, true) = torus.face (false, false) := h 0
  have h1 : torus.face (false, true) = torus.face (true, true) := h 1
  have h2 : torus.face (true, false) = torus.face (false, true) := h 2
  have h3 : ∀ a : Bool × Bool, torus.face a = torus.face (true, true) := by
    rintro ⟨_ | _, _ | _⟩
    exacts [h0.symm, h1, h2.trans h1, rfl]
  exact (h3 a).trans (h3 b).symm

theorem torus_isFine : torus.IsFine := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h : ∀ i j : Fin 4, ([(true, true), (false, true), (true, false), (false, false)] :
      List (Bool × Bool))[i] = [(true, true), (false, true), (true, false), (false, false)][j] →
        i = j := by decide
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    exact congrArg (Sigma.mk ()) (h i j hij)
  · rintro ⟨_ | _, _ | _⟩
    exacts [⟨⟨(), (3 : Fin 4)⟩, rfl⟩, ⟨⟨(), (1 : Fin 4)⟩, rfl⟩, ⟨⟨(), (2 : Fin 4)⟩, rfl⟩,
      ⟨⟨(), (0 : Fin 4)⟩, rfl⟩]
  · have : Subsingleton torus.Face := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Quot.mk_surjective x
      obtain ⟨b, rfl⟩ := Quot.mk_surjective y
      exact torus_face_eq a b⟩
    have : Nonempty torus.Face := ⟨torus.face (true, true)⟩
    exact Nat.card_unique.symm

omit [Finite Γ] in
open scoped Classical in
theorem extensionCount_torus (c₀ c₁ : torus.Line → Γ) :
    extensionCount (torus.cylinder torus_isFine) c₀ c₁ = if c₀ = c₁ then Nat.card Γ else 0 := by
  have h0 : ∀ (c : torus.CylinderSheet → Γ) (e : torus.Line),
      wordSum c ((torus.cylinder torus_isFine).edgeWord e) =
        c (torus.wall e true) - c (torus.wall e false) := fun c e =>
    (wordSum_cylinder torus_isFine c e).trans (by
      rw [torus_face_eq (e, true) (e, false), sub_self, add_zero])
  split_ifs with h
  · subst h
    refine Nat.card_congr (Equiv.ofBijective (fun c => c.1 (.inr (torus.face (true, true))))
      ⟨?_, fun y => ⟨⟨Sum.elim (fun a => c₀ a.1) fun _ => y, ⟨rfl, rfl⟩, fun e =>
        (h0 _ e).trans (sub_self _)⟩, rfl⟩⟩)
    rintro ⟨c, ⟨h₀, h₁⟩, h⟩ ⟨c', ⟨h₀', h₁'⟩, h'⟩ hc
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨e, _ | _⟩ | f := x
    · exact (congrFun h₀ e).trans (congrFun h₀' e).symm
    · exact (congrFun h₁ e).trans (congrFun h₁' e).symm
    · obtain ⟨a, rfl⟩ := Quot.mk_surjective f
      have ha : torus.face a = torus.face (true, true) := torus_face_eq _ _
      exact (congrArg (fun f => c (.inr f)) ha).trans
        (Eq.trans hc (congrArg (fun f => c' (.inr f)) ha.symm))
  · have : IsEmpty {c : torus.CylinderSheet → Γ // (c ∘ (torus.cylinder torus_isFine).bd₀ = c₀ ∧
        c ∘ (torus.cylinder torus_isFine).bd₁ = c₁) ∧
        ∀ e, wordSum c ((torus.cylinder torus_isFine).edgeWord e) = 0} := by
      refine ⟨fun c => h (funext fun e => ?_)⟩
      have h1 := sub_eq_zero.mp ((h0 c.1 e).symm.trans (c.2.2 e))
      exact (congrFun c.2.1.1 e).symm.trans (h1.symm.trans (congrFun c.2.1.2 e))
    exact Nat.card_of_isEmpty

omit [Finite Γ] in
theorem wordSum_torus (c : torus.Line → Γ) (β : torus.Vertex) : wordSum c (torus.word β) = 0 := by
  change c true + (c false + (-c true + (-c false + 0))) = 0
  abel

section Torus

variable [CharZero k]
  (db : ∀ c : torus.CylinderSheet → Γ, ∀ e, EdgeDualBases (grading Γ k) c
    ((torus.cylinder torus_isFine).edgeWord e))
  (d : ∀ c : labelColoring (grading Γ k) torus.label, ∀ β,
    EdgeDualBases (grading Γ k) c.1 (torus.word β))

/-- The cylinder over the torus acts as the identity. -/
theorem linearMap_torus : (torus.cylinder torus_isFine).linearMap (grading Γ k)
    (evaluation Γ k) db d d = LinearMap.id := by
  classical
  have := Fintype.ofFinite (labelColoring (grading Γ k) torus.label)
  have h : (Nat.card Γ : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine DirectSum.linearMap_ext _ fun c₀ => LinearMap.ext fun x => ?_
  obtain ⟨t, rfl⟩ := exists_eq_smul_ones (wordSum_torus c₀.1) x
  rw [map_smul, map_smul]
  refine congrArg (t • ·) ((linearMap_lof _ db d d c₀ _).trans ?_)
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single c₀]
  · rw [coloredMap_ones _ _ _ _ _ _ (wordSum_torus c₀.1) (wordSum_torus c₀.1), map_smul,
      extensionCount_torus, if_pos rfl]
    refine (congrArg (· • _) ?_).trans (one_smul k _)
    change (Nat.card Γ : k) ^ 1 * (Nat.card Γ : k) ^ (-2 : ℤ) * Nat.card Γ = 1
    field_simp
  · intro c₁ _ hc
    rw [coloredMap_ones _ _ _ _ _ _ (wordSum_torus c₀.1) (wordSum_torus c₁.1),
      extensionCount_torus, if_neg fun h => hc (Subtype.ext h.symm), Nat.cast_zero, mul_zero,
      zero_smul, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem finrank_stateSpace_torus : Module.finrank k
    (stateSpace (grading Γ k) torus torus_isFine (evaluation Γ k) db d) = Nat.card Γ ^ 2 := by
  classical
  have := Fintype.ofFinite (labelColoring (grading Γ k) torus.label)
  have e : ∀ c : labelColoring (grading Γ k) torus.label,
      k ≃ₗ[k] boundarySpace (grading Γ k) torus c.1 := fun c =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (ones k (wordSum_torus c.1)))
      ⟨smul_left_injective_of_ne_zero (ones_ne_zero _), fun x => by
        obtain ⟨t, ht⟩ := exists_eq_smul_ones (wordSum_torus c.1) x
        exact ⟨t, ht.symm⟩⟩
  have := fun c => Module.Free.of_equiv (e c)
  have := fun c => Module.Finite.equiv (e c)
  rw [stateSpace, linearMap_torus, LinearMap.range_id, finrank_top]
  refine (Module.finrank_directSum k fun c : labelColoring (grading Γ k) torus.label =>
    boundarySpace (grading Γ k) torus c.1).trans ?_
  rw [Finset.sum_congr rfl fun c _ => (e c).finrank_eq.symm.trans (Module.finrank_self k),
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ => rfl)).trans (Nat.card_fun.trans ?_)
  exact congrArg _ (Nat.card_eq_fintype_card (α := Bool))

end Torus

end GradedTuraevViro.GradedLines

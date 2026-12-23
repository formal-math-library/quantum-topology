/-
Closed disoriented surfaces as multiples of the empty surface.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting

/-!
# Closed surfaces are scalars

Over any ring and any unit `ω`, removing closed seams, trading handles for dots and deleting spheres
with one dot reduce every closed disoriented surface to a multiple of the empty one.  As the
relations are homogeneous, a closed surface of degree other than zero is zero: in particular, with
no dots and any seams, one of Euler characteristic other than zero, so of even genus if connected
and orientable.

## Main results

* `ClarkMorrisonWalker.ofSurface_eq_erase_of_dottedSphere`: a free sphere with one dot.
* `ClarkMorrisonWalker.DisCob.exists_eq_smul_id`: the endomorphisms of the empty smoothing.
* `ClarkMorrisonWalker.DisCob.ofSurface_eq_zero_of_degree_ne_zero`.
* `ClarkMorrisonWalker.DisCob.ofSurface_eq_zero_of_eulerChar_ne_zero`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum LocalPicture DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

/-- A surface with a free sphere with one dot is one surface glued to that sphere in a ball; glued
to an empty ball it is the surface without the sphere. -/
theorem exists_dottedSphereCut (M : DisorientedSurface S T) (r₀ : M.Region)
    (hr : ∀ p, M.regionOf p ≠ r₀) (heuler : M.euler r₀ = 2) (hdots : M.dots r₀ = 1) :
    ∃ f : DisorientedSurface S (T.disjointUnion DisorientedSmoothing.empty),
      (f.comp ((sphere.withDots fun _ => 1).insertPicture T)).IsHomeomorphic M ∧
      (f.comp ((DisorientedSurface.product DisorientedSmoothing.empty).insertPicture
        T)).IsHomeomorphic (M.eraseRegion r₀ hr) := by
  let X := M.eraseRegion r₀ hr
  let ρ : PEmpty.{1} → X.Region := PEmpty.elim
  let P := sphere.withDots fun _ => 1
  let Q := DisorientedSurface.product DisorientedSmoothing.empty
  let _ : Fintype M.Region := Fintype.ofFinite _
  let _ : Fintype X.Region := (inferInstance : Fintype {r : M.Region // r ≠ r₀})
  let _ : Fintype P.Region := (inferInstance : Fintype Unit)
  let _ : Fintype Q.Region := (inferInstance : Fintype (PEmpty.{1} ⊕ PEmpty.{1} × Bool))
  have hn : ∀ x : X.Region, (Nat.card {k // ρ k = x} : ℤ) = 0 := fun x => by simp
  let κ' : M.Region → X.Region ⊕ P.Region := fun r =>
    if h : r = r₀ then inr () else inl ⟨r, h⟩
  have hκ' : ∀ a, κ' (Sum.elim Subtype.val (fun _ => r₀) a) = a := by
    rintro (x | u)
    exacts [dif_neg x.2, dif_pos rfl]
  have hsplit : ∀ {α : Type} [AddCommMonoid α] (f : M.Region → α) (g : α),
      f r₀ = g → ∀ r, f r =
        (∑ x : {r // r ≠ r₀}, if x.1 = r then f x.1 else 0) +
          ∑ _u : Unit, if r₀ = r then g else 0 := by
    intro α _ f g hfg r
    rw [show (∑ _u : Unit, if r₀ = r then g else 0) = if r₀ = r then g else 0 from
      Fintype.sum_unique _]
    by_cases h : r = r₀
    · subst h
      rw [Finset.sum_eq_zero fun x _ => if_neg x.2, zero_add, if_pos rfl, hfg]
    · rw [Finset.sum_eq_single (⟨r, h⟩ : {r // r ≠ r₀})
        (fun x _ hx => if_neg fun e => hx (Subtype.ext e)) (by simp), if_pos rfl,
        if_neg (Ne.symm h), add_zero]
  have hite : ∀ {α : Type} {q : Prop} {i j : Decidable q} {a b z : α}, a = b →
      @ite α q i a z = @ite α q j b z := by
    intro α q i j a b z h
    subst h
    congr
  have hh : ((X.puncture ρ).comp (P.insertPicture T)).IsHomeomorphic M := by
    refine X.puncture_comp_picture ρ P id PEmpty.elim inl Subtype.val (fun _ => r₀) κ'
      (fun _ => rfl) ?_ (fun _ => rfl) (fun r => ?_) (fun p => ?_) (fun k => k.elim)
      (fun z _ => z.elim) (fun a => congrArg (fun y => Quot.mk _ (Sum.map id inr y)) (hκ' a).symm)
      (fun r => ?_) fun r => ?_
    · rintro (z | z)
      exacts [rfl, z.elim]
    · simp only [κ']
      split_ifs with h
      exacts [h.symm, rfl]
    · rcases p with c | c | z <;> rfl
    · refine (hsplit M.euler 2 heuler r).trans ?_
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => hite ?_)
        (Finset.sum_congr rfl fun p _ => hite rfl)
      exact (by rw [hn x, sub_zero]; rfl : M.euler x.1 = X.euler x - (Nat.card {k // ρ k = x} : ℤ))
    · refine (hsplit M.dots 1 hdots r).trans ?_
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => hite rfl)
        (Finset.sum_congr rfl fun p _ => hite rfl)
  have hR : IsEmpty Q.Region := inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1} × Bool))
  have hZ : IsEmpty Q.Seam := inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1}))
  have hQ : ((X.puncture ρ).comp (Q.insertPicture T)).IsHomeomorphic X := by
    refine X.puncture_comp_picture ρ Q id hZ.elim inl id hR.elim inl (fun _ => rfl)
      ?_ (fun _ => rfl) (fun _ => rfl) (fun p => ?_) (fun k => k.elim)
      (fun z _ => hZ.elim z) ?_ (fun r => ?_) fun r => ?_
    · rintro (z | z)
      exacts [rfl, hZ.elim z]
    · rcases p with c | c | z <;> rfl
    · rintro (x | u)
      exacts [rfl, hR.elim u]
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset Q.Region)) fun p _ => hR.elim p, add_zero]
      refine ((sum_ite_id (fun x => X.euler x - (Nat.card {k // ρ k = x} : ℤ)) r).trans ?_).symm
      rw [hn r, sub_zero]
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset Q.Region)) fun p _ => hR.elim p, add_zero]
      exact (sum_ite_id X.dots r).symm
  exact ⟨_, hh, hQ⟩

/-- **A free sphere with one dot can be deleted**, in any surface. -/
theorem ofSurface_eq_erase_of_dottedSphere (M : DisorientedSurface S T) (r₀ : M.Region)
    (hr : ∀ p, M.regionOf p ≠ r₀) (heuler : M.euler r₀ = 2) (hdots : M.dots r₀ = 1) :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface (M.eraseRegion r₀ hr) := by
  obtain ⟨f, hM, hX⟩ := exists_dottedSphereCut M r₀ hr heuler hdots
  rw [← SplitSlide.ofSurface_comp hM, ← SplitSlide.ofSurface_comp hX]
  erw [SplitSlide.ofSurface_insertPicture_eq
    (Q := DisorientedSurface.product DisorientedSmoothing.empty) (a := (1 : R))
    (.inr (.inl rfl)) T]
  rw [one_smul]

/-- The number that each reduction of seamless closed surfaces lowers. -/
def complexity {K : Type} [Fintype K] (χ : K → ℤ) : ℕ := ∑ r, ((2 - χ r).toNat + 1)

/-- A closed seamless surface is a multiple of the empty surface. -/
theorem exists_ofSurface_eq_smul_id_of_isEmpty
    (M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [IsEmpty M.Seam] :
    ∃ c : R, (DisCob.ofSurface M :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = c • 𝟙 _ := by
  suffices h : ∀ (n : ℕ)
      (M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
      [IsEmpty M.Seam] [Fintype M.Region], complexity M.euler ≤ n →
      ∃ c : R, (DisCob.ofSurface M :
        (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = c • 𝟙 _ by
    let _ : Fintype M.Region := Fintype.ofFinite _
    exact h _ M le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ _ hn
    have hP : IsEmpty (BoundaryPiece DisorientedSmoothing.empty DisorientedSmoothing.empty
        M.Seam) := ⟨fun p => by
      rcases p with c | c | ⟨z, -⟩
      exacts [c.elim, c.elim, isEmptyElim z]⟩
    rcases isEmpty_or_nonempty M.Region with hR | ⟨⟨r₀⟩⟩
    · refine ⟨1, ?_⟩
      rw [one_smul, ← DisCob.ofSurface_product]
      refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
      have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
        inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1} × Bool))
      have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Seam :=
        inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1}))
      exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun m => isEmptyElim m,
        fun p => hP.elim p, fun r => isEmptyElim r, fun r => isEmptyElim r⟩
    · obtain ⟨g, hg⟩ := M.exists_genus_closedSeams r₀
      have hc : Nat.card {p // M.regionOf p = r₀} = 0 := Nat.card_of_isEmpty
      rw [hc, Nat.cast_zero, sub_zero] at hg
      rcases Nat.lt_or_ge 1 (M.dots r₀) with h2 | h1
      · exact ⟨0, by rw [ofSurface_eq_zero_of_two_le_dots M r₀ h2, zero_smul]⟩
      rcases Nat.eq_zero_or_pos g with rfl | hpos
      · have he : M.euler r₀ = 2 := by simpa using hg
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1'
        · exact ⟨0, by rw [ofSurface_eq_zero_of_sphere M r₀ (fun p => hP.elim p) he h0, zero_smul]⟩
        · let X := M.eraseRegion r₀ fun p => hP.elim p
          let _ : Fintype X.Region := (inferInstance : Fintype {r : M.Region // r ≠ r₀})
          have : IsEmpty X.Seam := inferInstanceAs (IsEmpty M.Seam)
          have hlt : complexity X.euler < n := by
            have hs :
                complexity X.euler = ∑ r ∈ Finset.univ.erase r₀, ((2 - M.euler r).toNat + 1) :=
              (Finset.sum_subtype (Finset.univ.erase r₀) (fun x => by simp)
                fun r => (2 - M.euler r).toNat + 1).symm
            have ht := Finset.add_sum_erase Finset.univ (fun r => (2 - M.euler r).toNat + 1)
              (Finset.mem_univ r₀)
            simp only [complexity] at hn hs ⊢
            omega
          obtain ⟨c, hc⟩ := ih _ hlt X le_rfl
          exact ⟨c, by rw [ofSurface_eq_erase_of_dottedSphere M r₀ (fun p => hP.elim p) he h1',
            hc]⟩
      · have hlow : M.euler r₀ + Nat.card {p // M.regionOf p = r₀} < 2 := by
          rw [hc, hg]
          omega
        let X := lessHandle M r₀ hlow
        let X' := X.addDot r₀
        let _ : Fintype X'.Region := (inferInstance : Fintype M.Region)
        have : IsEmpty X'.Seam := inferInstanceAs (IsEmpty M.Seam)
        have hlt : complexity X'.euler < n := by
          refine lt_of_lt_of_le ?_ hn
          refine Finset.sum_lt_sum (s := (Finset.univ : Finset M.Region))
            (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
          · show (2 - (M.euler r + if r = r₀ then 2 else 0)).toNat + 1 ≤ _
            split_ifs <;> omega
          · show (2 - (M.euler r₀ + if r₀ = r₀ then 2 else 0)).toNat + 1 < _
            rw [if_pos rfl]
            omega
        obtain ⟨c, hc'⟩ := ih _ hlt X' le_rfl
        exact ⟨c + c, by rw [ofSurface_eq_handle M r₀ hlow, hc', add_smul]⟩

/-- Every closed surface is a multiple of the empty surface. -/
theorem exists_ofSurface_eq_smul_id
    (M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    ∃ c : R, (DisCob.ofSurface M :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = c • 𝟙 _ := by
  suffices h : ∀ (n : ℕ)
      (M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty),
      Nat.card M.Seam = n → ∃ c : R, (DisCob.ofSurface M :
        (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = c • 𝟙 _ from h _ M rfl
  intro n
  induction n with
  | zero =>
    intro M h
    have : IsEmpty M.Seam :=
      (Nat.card_eq_zero.1 h).resolve_right (not_infinite_iff_finite.2 inferInstance)
    exact exists_ofSurface_eq_smul_id_of_isEmpty M
  | succ n ih =>
    intro M h
    obtain ⟨z⟩ : Nonempty M.Seam := (Nat.card_pos_iff.1 (h ▸ n.succ_pos)).1
    have hk : Nat.card {w : M.Seam // w ≠ z} = n := by
      let _ : Fintype M.Seam := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at h ⊢
      simp [Fintype.card_subtype_compl, h]
    obtain ⟨a, ha⟩ := ih ((removeSeam M z).addDot (backSide M z)) hk
    obtain ⟨b, hb⟩ := ih ((removeSeam M z).addDot (fringeSide M z)) hk
    exact ⟨((ω⁻¹ : Rˣ) : R) * a + (ω : R) * b,
      by rw [ofSurface_removeSeam M z, ha, hb, smul_smul, smul_smul, add_smul]⟩

namespace DisCob

/-- **The endomorphisms of the empty smoothing are the multiples of the empty surface.** -/
theorem exists_eq_smul_id
    (x : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of DisorientedSmoothing.empty) :
    ∃ c : R, x = c • 𝟙 _ := by
  have : (classFunctor R ω).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel ω)).Full
  obtain ⟨a, rfl⟩ := (classFunctor R ω).map_surjective
    (X := Free.of R DisorientedSmoothing.empty) (Y := Free.of R DisorientedSmoothing.empty) x
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨0, ((classFunctor R ω).map_zero _ _).trans (zero_smul R _).symm⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, ((classFunctor R ω).map_add).trans
      ((congrArg₂ (· + ·) hc hd).trans (add_smul c d _).symm)⟩
  | single f c =>
    induction f using Quotient.ind with | _ Y => ?_
    obtain ⟨d, hd⟩ := exists_ofSurface_eq_smul_id (R := R) (ω := ω) Y
    exact ⟨c * d, ((map_single (R := R) (ω := ω) _ c).trans (congrArg (c • ·) hd)).trans
      (smul_smul c d _)⟩

/-- The empty surface has degree zero. -/
theorem id_empty_mem_ofDegree_zero :
    𝟙 (of DisorientedSmoothing.empty : DisCob R ω) ∈
      ofDegree R ω 0 DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  Submodule.subset_span ⟨DisorientedCobordism.mk (DisorientedSurface.product _),
    DisorientedSurface.degree_product _, ofSurface_product.symm⟩

/-- **A closed surface of degree other than zero is zero**, whatever its seams. -/
theorem ofSurface_eq_zero_of_degree_ne_zero
    {M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h : M.degree ≠ 0) :
    (ofSurface M : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_id (R := R) (ω := ω) (ofSurface M)
  have h1 : ofSurface M ∈
      ofDegree R ω M.degree DisorientedSmoothing.empty DisorientedSmoothing.empty :=
    Submodule.subset_span ⟨DisorientedCobordism.mk M, rfl, rfl⟩
  have e := congrArg (degreePart R ω _ _ M.degree) hc
  rw [degreePart_of_mem h1, if_pos rfl,
    degreePart_of_mem (Submodule.smul_mem _ c id_empty_mem_ofDegree_zero), if_neg (Ne.symm h)] at e
  exact e

/-- A closed surface without dots whose Euler characteristic is not zero, as for a connected
orientable one of even genus, is zero whatever its seams. -/
theorem ofSurface_eq_zero_of_eulerChar_ne_zero
    {M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (hd : ∀ r, M.dots r = 0) (h : M.eulerChar ≠ 0) :
    (ofSurface M : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 :=
  ofSurface_eq_zero_of_degree_ne_zero (M := M) (by simpa [DisorientedSurface.degree, hd] using h)

end DisCob

end ClarkMorrisonWalker

end

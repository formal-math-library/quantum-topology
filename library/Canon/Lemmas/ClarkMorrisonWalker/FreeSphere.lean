/-
A component that is a sphere without seams makes a surface vanish.
-/
import Canon.Lemmas.ClarkMorrisonWalker.Halves
import Canon.Lemmas.ClarkMorrisonWalker.NeckCut

/-!
# Free spheres

A sphere without dots is zero, beside any surface: a surface with a region of Euler characteristic
two without dots on which no piece of boundary lies is zero, for every ring and every `ω`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.puncture_comp_picture`: a picture with seams glued on
  circles cut into a surface.
* `ClarkMorrisonWalker.ofSurface_eq_zero_of_sphere`: a surface with a free sphere.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function LocalPicture

variable {S T : DisorientedSmoothing}

private theorem ite_congr_inst {α : Type*} {q : Prop} {i j : Decidable q} {a b z : α} (h : a = b) :
    @ite α q i a z = @ite α q j b z := by
  subst h
  rw [Subsingleton.elim i j]

namespace DisorientedSurface

variable (X : DisorientedSurface S T) {C : Type} [Finite C] (ρ : C → X.Region)

/-- A picture glued on the circles cut into a surface: the seams of the two side by side, the
regions merged as the picture joins them. -/
theorem puncture_comp_picture {M : DisorientedSurface S T}
    (P : DisorientedSurface (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty)
    [Fintype P.Region] [Fintype X.Region]
    (φX : X.Seam → M.Seam) (φP : P.Seam → M.Seam) (φ' : M.Seam → X.Seam ⊕ P.Seam)
    (κ : X.Region → M.Region) (π : P.Region → M.Region) (κ' : M.Region → X.Region ⊕ P.Region)
    (hφ : ∀ z, Sum.elim φX φP (φ' z) = z) (hφ' : ∀ a, φ' (Sum.elim φX φP a) = a)
    (hz : ∀ m, φX (X.seamOf m) = M.seamOf m)
    (hκκ' : ∀ r, Sum.elim κ π (κ' r) = r)
    (hκ : ∀ p, κ (X.regionOf p) = M.regionOf (Sum.map id (Sum.map id (Prod.map φX id)) p))
    (hπ : ∀ k, π (P.regionOf (inl k)) = κ (ρ k))
    (hP : ∀ z b, π (P.regionOf (inr (inr (z, b)))) = M.regionOf (inr (inr (φP z, b))))
    (hclass : ∀ a, Quot.mk ((X.puncture ρ).RegionJoined (P.insertPicture T))
        (Sum.map id inr a) = Quot.mk _ (Sum.map id inr (κ' (Sum.elim κ π a))))
    (heuler : ∀ r, M.euler r =
      (∑ x, if κ x = r then X.euler x - (Nat.card {k // ρ k = x} : ℤ) else 0) +
        ∑ p, if π p = r then P.euler p else 0)
    (hdots : ∀ r, M.dots r =
      (∑ x, if κ x = r then X.dots x else 0) + ∑ p, if π p = r then P.dots p else 0) :
    ((X.puncture ρ).comp (P.insertPicture T)).IsHomeomorphic M := by
  have : Fintype T.Circle := Fintype.ofFinite _
  have : Fintype T.Source := Fintype.ofFinite _
  let _ : Fintype (X.puncture ρ).Region := (inferInstance : Fintype X.Region)
  let _ : Fintype (P.insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))
  let _ : Fintype ((T.disjointUnion (DisorientedSmoothing.ofCircles C)).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ PEmpty) × Bool))
  let φ : X.Seam ⊕ (T.Mark ⊕ P.Seam) → M.Seam :=
    Sum.elim φX (Sum.elim (fun m => φX (X.seamOf (inr m))) φP)
  let up : T.Circle ⊕ T.Source × Bool → X.Region :=
    Sum.elim (fun c => X.regionOf (inr (inl c)))
      fun x => X.regionOf (sidePiece X.seamOf (inr (inl x.1)) x.2)
  let ψ : X.Region ⊕ ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region) → M.Region :=
    Sum.elim κ (Sum.elim (fun a => κ (up a)) π)
  have hstrip : ∀ (t : T.Sink) i,
      X.regionOf (sidePiece X.seamOf (inr (inr t)) i) = up (inr (T.interval.symm (t, i))) :=
    fun t i => (X.regionOf_step _ _ (.inr ⟨T.interval.symm (t, i), rfl, by simp⟩)).symm
  have hφq : ∀ a, φ (Sum.map id inr a) = Sum.elim φX φP a := by rintro (z | z) <;> rfl
  have hψq : ∀ a, ψ (Sum.map id inr a) = Sum.elim κ π a := by rintro (z | z) <;> rfl
  refine comp_isHomeomorphic_of φ (fun z => Sum.map id inr (φ' z)) ψ
    (fun r => Sum.map id inr (κ' r)) ?_ ?_ ?_ (fun z => (hφq _).trans (hφ z))
    (fun r => (hψq _).trans (hκκ' r)) ?_ ?_ (fun m => hz (inl m))
    (fun m => ?_) (fun c => hκ (inl c)) (fun c => hκ (inr (inl c))) ?_ ?_ ?_ ?_
  · rintro ((s | s) | (t | t))
    exacts [rfl, s.elim, rfl, t.elim]
  · rintro (c | k)
    exacts [rfl, (hπ k).symm]
  · rintro ((s | s) | (t | t)) i
    exacts [rfl, s.elim, congrArg κ (hstrip t i), t.elim]
  · rintro (z | (m | z))
    · exact congrArg (fun y => Quot.mk _ (Sum.map id inr y)) (hφ' (inl z)).symm
    · refine Eq.trans ?_ (congrArg (fun y => Quot.mk _ (Sum.map id inr y))
        (hφ' (inl (X.seamOf (inr m)))).symm)
      refine (Quot.sound ⟨Sum.map inl inl m, ?_, ?_⟩).symm <;> rcases m with s | t <;> rfl
    · exact congrArg (fun y => Quot.mk _ (Sum.map id inr y)) (hφ' (inr z)).symm
  · rintro (x | ((c | ⟨s, i⟩) | p))
    · exact hclass (inl x)
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm.trans (hclass (inl _))
    · exact (Quot.sound (.inr ⟨inl (inl s), i, rfl, rfl⟩)).symm.trans (hclass (inl _))
    · exact hclass (inr p)
  · rcases m with s | t <;> exact hz _
  · intro z i
    exact hκ (inr (inr (z, i)))
  · rintro ((s | t) | z) i
    · exact hκ (sidePiece X.seamOf (inr (inl s)) i)
    · exact (congrArg κ (hstrip t i)).symm.trans (hκ (sidePiece X.seamOf (inr (inr t)) i))
    · exact hP z i
  · intro r
    refine (heuler r).trans ?_
    let strip : T.Source × Bool → ℤ := fun x => if κ (up (inr x)) = r then 1 else 0
    have hg : (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ P.Region, if ψ (inr a) = r then
        Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) P.euler a else 0) =
        (∑ x, strip x) + ∑ p, if π p = r then P.euler p else 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
      rfl
    have hs : (∑ x : (T.Source ⊕ PEmpty) × Bool, if ψ (inl ((X.puncture ρ).regionOf
        (sidePiece (X.puncture ρ).seamOf (inr (inl x.1)) x.2))) = r then (1 : ℤ) else 0) =
        ∑ x, strip x :=
      Fintype.sum_equiv ((Equiv.sumEmpty T.Source PEmpty).prodCongr (Equiv.refl Bool)) _ _
        (by rintro ⟨s | s, i⟩; exacts [rfl, s.elim])
    erw [hg, hs]
    show _ = (∑ x, if κ x = r then X.euler x - (Nat.card {k // ρ k = x} : ℤ) else 0) + _ - _
    ring
  · intro r
    refine (hdots r).trans (congrArg (_ + ·) ?_)
    show _ = ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ P.Region,
      if ψ (inr a) = r then Sum.elim (fun _ => 0) P.dots a else 0
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
    rfl

variable (M : DisorientedSurface S T) (r₀ : M.Region)

/-- The surface without a region on which no piece of boundary lies. -/
def eraseRegion (hr : ∀ p, M.regionOf p ≠ r₀) : DisorientedSurface S T where
  Seam := M.Seam
  Region := {r : M.Region // r ≠ r₀}
  seamOf := M.seamOf
  regionOf p := ⟨M.regionOf p, hr p⟩
  regionOf_step p q h := Subtype.ext (M.regionOf_step p q h)
  euler r := M.euler r.1
  dots r := M.dots r.1
  seam_ends := M.seam_ends
  exists_genus r := by
    obtain ⟨g, hg⟩ := M.exists_genus r.1
    refine ⟨g, hg.trans ?_⟩
    congr 1
    refine congrArg Nat.cast (Nat.card_congr ?_).symm
    exact Quot.congr (Equiv.subtypeEquivRight fun p => Subtype.ext_iff) fun p q => Iff.rfl

end DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **A surface with a free sphere without dots is zero.** -/
theorem ofSurface_eq_zero_of_sphere (M : DisorientedSurface S T) (r₀ : M.Region)
    (hr : ∀ p, M.regionOf p ≠ r₀) (heuler : M.euler r₀ = 2) (hdots : M.dots r₀ = 0) :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = 0 := by
  let X := M.eraseRegion r₀ hr
  let ρ : PEmpty → X.Region := PEmpty.elim
  let _ : Fintype M.Region := Fintype.ofFinite _
  let _ : Fintype X.Region := (inferInstance : Fintype {r : M.Region // r ≠ r₀})
  let _ : Fintype sphere.Region := (inferInstance : Fintype Unit)
  let κ' : M.Region → X.Region ⊕ sphere.Region := fun r =>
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
  have hh : ((X.puncture ρ).comp (sphere.insertPicture T)).IsHomeomorphic M := by
    refine X.puncture_comp_picture ρ sphere id PEmpty.elim inl Subtype.val (fun _ => r₀) κ'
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
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ite_congr_inst ?_)
        (Finset.sum_congr rfl fun p _ => ite_congr_inst rfl)
      exact (by simp : M.euler x.1 = M.euler x.1 - (Nat.card {k // ρ k = x} : ℤ))
    · refine (hsplit M.dots 0 hdots r).trans ?_
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ite_congr_inst rfl)
        (Finset.sum_congr rfl fun p _ => ite_congr_inst rfl)
  have hzero : (DisCob.ofSurface (sphere.insertPicture T) :
      (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) = 0 := by
    rw [SplitSlide.ofSurface_insertPicture_eq (Q := sphere) (a := (0 : R))
      (by simp [localRelations]) T, zero_smul]
  rw [← SplitSlide.ofSurface_comp hh]
  exact (congrArg (_ ≫ ·) hzero).trans Limits.comp_zero

end ClarkMorrisonWalker

end

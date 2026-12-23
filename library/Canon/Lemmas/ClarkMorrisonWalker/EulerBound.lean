/-
The Euler characteristic of a surface is bounded by twice its number of components.
-/
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A bound on the Euler characteristic

A disoriented surface has, with a disc on each cycle of its ends, at most twice as great an Euler
characteristic as it has components.  This is linear algebra modulo two: the incidences of seams
and intervals are orthogonal to those of the regions and discs, and the kernels of both are
functions of the component.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.eulerChar_add_le`.
-/

namespace ClarkMorrisonWalker

open Sum

variable {α β γ η : Type}

/-- The sum of the values at two points, as a linear map. -/
def sumAt (a b : α) : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : α => ZMod 2) a +
    LinearMap.proj (R := ZMod 2) (φ := fun _ : α => ZMod 2) b

/-- Ranks of two maps with orthogonal images add up to at most the dimension. -/
theorem finrank_range_add_le [Fintype α] [Fintype β] [Fintype η]
    (f : (α → ZMod 2) →ₗ[ZMod 2] η → ZMod 2) (g : (β → ZMod 2) →ₗ[ZMod 2] η → ZMod 2)
    (h : ∀ x y, ∑ e, f x e * g y e = 0) :
    Module.finrank (ZMod 2) (LinearMap.range f) + Module.finrank (ZMod 2) (LinearMap.range g) ≤
      Fintype.card η := by
  classical
  have hz : (LinearMap.toMatrix' f).transpose * LinearMap.toMatrix' g = 0 := by
    ext i j
    simpa [Matrix.mul_apply] using h (Pi.single i 1) (Pi.single j 1)
  have key := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Matrix.rank_transpose] at key
  have e : ∀ {ι : Type} [Fintype ι] (k : (ι → ZMod 2) →ₗ[ZMod 2] η → ZMod 2),
      (LinearMap.toMatrix' k).mulVecLin = k := fun k =>
    (Matrix.toLin'_apply' _).symm.trans (Matrix.toLin'_toMatrix' k)
  simp only [Matrix.rank] at key
  rw [e f, e g] at key
  exact key

/-- A map whose kernel consists of functions of a projection has rank at least the number of
points less the number of their projections. -/
theorem card_le_finrank_range_add [Fintype α] [Fintype γ] {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] (f : (α → ZMod 2) →ₗ[ZMod 2] W) (π : α → γ)
    (h : ∀ x, f x = 0 → ∃ g : γ → ZMod 2, ∀ a, x a = g (π a)) :
    Fintype.card α ≤ Module.finrank (ZMod 2) (LinearMap.range f) + Fintype.card γ := by
  have hk : LinearMap.ker f ≤ LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) π) := fun x hx =>
    (h x hx).imp fun g hg => funext fun a => (hg a).symm
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (Submodule.finrank_mono hk).trans
    (LinearMap.finrank_range_le (LinearMap.funLeft (ZMod 2) (ZMod 2) π))
  simp only [Module.finrank_pi] at h1 h2
  omega

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing}

/-- The intervals, closed seams and circles of a surface. -/
abbrev Incidence (Y : DisorientedSurface S T) : Type :=
  (S.Source × Bool ⊕ T.Source × Bool) ⊕ {z : Y.Seam // ∀ m, Y.seamOf m ≠ z} ⊕ S.Circle ⊕ T.Circle

/-- The boundary curves of all regions. -/
abbrev Curve (Y : DisorientedSurface S T) : Type := Quot (IntervalStep Y.seamOf)

variable (Y : DisorientedSurface S T)

/-- The incidences of seams, circles and regions with intervals and curves. -/
noncomputable def vertexMap :
    (((S.Circle ⊕ T.Circle ⊕ Y.Seam) ⊕ Y.Region) → ZMod 2) →ₗ[ZMod 2]
      Y.Incidence ⊕ Y.Curve → ZMod 2 :=
  LinearMap.pi fun e =>
    match e with
    | inl (inl (inl x)) => sumAt (inl (inr (inr (Y.seamOf (inl (inl x.1)))))) (inl (inr (inr (Y.seamOf (inl (inr (S.interval x).1))))))
    | inl (inl (inr x)) => sumAt (inl (inr (inr (Y.seamOf (inr (inl x.1)))))) (inl (inr (inr (Y.seamOf (inr (inr (T.interval x).1))))))
    | inl (inr _) => 0
    | inr q => sumAt (inl (Sum.map id (Sum.map id Prod.fst) q.out)) (inr (Y.regionOf q.out))

/-- The incidences of regions and discs on the ends with intervals, closed seams and circles. -/
noncomputable def faceMap :
    (Y.Region ⊕ S.EndCycle ⊕ T.EndCycle → ZMod 2) →ₗ[ZMod 2] Y.Incidence ⊕ Y.Curve → ZMod 2 :=
  LinearMap.pi fun e =>
    match e with
    | inl (inl (inl x)) => sumAt (inr (inl (Quot.mk _ (inr (inl x.1))))) (inl (Y.regionOf (inr (inr (Y.seamOf (inl (inl x.1)), x.2)))))
    | inl (inl (inr x)) => sumAt (inr (inr (Quot.mk _ (inr (inl x.1))))) (inl (Y.regionOf (inr (inr (Y.seamOf (inr (inl x.1)), x.2)))))
    | inl (inr (inl z)) => sumAt (inl (Y.regionOf (inr (inr (z.1, true))))) (inl (Y.regionOf (inr (inr (z.1, false)))))
    | inl (inr (inr (inl c))) => sumAt (inr (inl (Quot.mk _ (inl c)))) (inl (Y.regionOf (inl c)))
    | inl (inr (inr (inr c))) => sumAt (inr (inr (Quot.mk _ (inl c)))) (inl (Y.regionOf (inr (inl c))))
    | inr _ => 0

end DisorientedSurface

namespace DisorientedSurface

open DisorientedSurface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- The kernel of the vertex map consists of functions of the component. -/
theorem exists_of_vertexMap_eq_zero
    (y : (S.Circle ⊕ T.Circle ⊕ Y.Seam) ⊕ Y.Region → ZMod 2) (hy : Y.vertexMap y = 0) :
    ∃ g : Y.Component → ZMod 2, ∀ a, y a = g (Sum.elim
      (Sum.elim (fun c => Y.compOf (Y.regionOf (inl c))) (Sum.elim
        (fun c => Y.compOf (Y.regionOf (inr (inl c)))) Y.seamComp)) Y.compOf a) := by
  have hstep : ∀ p q, IntervalStep Y.seamOf p q →
      y (inl (Sum.map id (Sum.map id Prod.fst) p)) =
        y (inl (Sum.map id (Sum.map id Prod.fst) q)) := by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact CharTwo.add_eq_zero.1 (congrFun hy (inl (inl (inl x))))
    · exact CharTwo.add_eq_zero.1 (congrFun hy (inl (inl (inr x))))
  have hp : ∀ p, y (inl (Sum.map id (Sum.map id Prod.fst) p)) = y (inr (Y.regionOf p)) := by
    intro p
    let q : Y.Curve := Quot.mk _ p
    have hq : Quot.mk _ q.out = (q : Y.Curve) := Quot.out_eq q
    have e1 : y (inl (Sum.map id (Sum.map id Prod.fst) q.out)) =
        y (inl (Sum.map id (Sum.map id Prod.fst) p)) := congrArg
      (Quot.lift (fun p => y (inl (Sum.map id (Sum.map id Prod.fst) p))) hstep) hq
    have e2 : Y.regionOf q.out = Y.regionOf p :=
      congrArg (Quot.lift Y.regionOf Y.regionOf_step) hq
    have e3 := CharTwo.add_eq_zero.1 (congrFun hy (inr q))
    exact e1.symm.trans (e3.trans (congrArg (fun r => y (inr r)) e2))
  refine ⟨Quot.lift (fun r => y (inr r)) ?_, ?_⟩
  · rintro _ _ ⟨z, rfl, rfl⟩
    exact (hp (inr (inr (z, true)))).symm.trans (hp (inr (inr (z, false))))
  · rintro ((c | c | z) | r)
    · exact hp (inl c)
    · exact hp (inr (inl c))
    · exact hp (inr (inr (z, true)))
    · rfl

/-- The kernel of the face map consists of functions of the component. -/
theorem exists_of_faceMap_eq_zero (x : Y.Region ⊕ S.EndCycle ⊕ T.EndCycle → ZMod 2)
    (hx : Y.faceMap x = 0) :
    ∃ g : Y.Component → ZMod 2, ∀ a, x a = g (Sum.elim Y.compOf Y.endComp a) := by
  let R : EndMark S T → Bool → ZMod 2 := fun m b => x (inl (Y.regionOf (sidePiece Y.seamOf m b)))
  let cap : EndMark S T → ZMod 2 := Sum.elim (fun m => x (inr (inl (Quot.mk _ (inr m)))))
    fun m => x (inr (inr (Quot.mk _ (inr m))))
  have side : ∀ m b, R m b = cap m := by
    have hs : ∀ z : S.Source × Bool, R (inl (inl z.1)) z.2 = cap (inl (inl z.1)) := fun z =>
      (CharTwo.add_eq_zero.1 (congrFun hx (inl (inl (inl z))))).symm
    have ht : ∀ z : T.Source × Bool, R (inr (inl z.1)) z.2 = cap (inr (inl z.1)) := fun z =>
      (CharTwo.add_eq_zero.1 (congrFun hx (inl (inl (inr z))))).symm
    rintro ((s | t) | (s | t)) b
    · exact hs (s, b)
    · obtain ⟨z, hz⟩ := S.interval.surjective (t, b)
      obtain rfl : (S.interval z).1 = t := by rw [hz]
      obtain rfl : (S.interval z).2 = b := by rw [hz]
      have e : R (inl (inl z.1)) z.2 = R (inl (inr (S.interval z).1)) (S.interval z).2 :=
        congrArg (fun r => x (inl r)) (Y.regionOf_step _ _ (.inl ⟨z, rfl, rfl⟩))
      refine e.symm.trans ((hs z).trans ?_)
      exact congrArg (fun c => x (inr (inl c))) (Quot.sound ⟨z, rfl, rfl⟩)
    · exact ht (s, b)
    · obtain ⟨z, hz⟩ := T.interval.surjective (t, b)
      obtain rfl : (T.interval z).1 = t := by rw [hz]
      obtain rfl : (T.interval z).2 = b := by rw [hz]
      have e : R (inr (inl z.1)) z.2 = R (inr (inr (T.interval z).1)) (T.interval z).2 :=
        congrArg (fun r => x (inl r)) (Y.regionOf_step _ _ (.inr ⟨z, rfl, rfl⟩))
      refine e.symm.trans ((ht z).trans ?_)
      exact congrArg (fun c => x (inr (inr c))) (Quot.sound ⟨z, rfl, rfl⟩)
  refine ⟨Quot.lift (fun r => x (inl r)) ?_, ?_⟩
  · rintro _ _ ⟨z, rfl, rfl⟩
    rcases Y.seam_ends z with h | ⟨m, _, -, -, h⟩
    · exact CharTwo.add_eq_zero.1 (congrFun hx (inl (inr (inl ⟨z, h⟩))))
    · obtain rfl := (h m).2 (.inl rfl)
      exact (side m true).trans (side m false).symm
  · rintro (r | e | e)
    · rfl
    · induction e using Quot.ind with
      | mk p =>
        rcases p with c | m
        · exact CharTwo.add_eq_zero.1 (congrFun hx (inl (inr (inr (inl c)))))
        · exact (side (inl m) true).symm
    · induction e using Quot.ind with
      | mk p =>
        rcases p with c | m
        · exact CharTwo.add_eq_zero.1 (congrFun hx (inl (inr (inr (inr c)))))
        · exact (side (inr m) true).symm

/-- The two maps have orthogonal images. -/
theorem sum_vertexMap_mul_faceMap [Fintype S.Source] [Fintype T.Source] [Fintype S.Circle]
    [Fintype T.Circle] [Fintype {z : Y.Seam // ∀ m, Y.seamOf m ≠ z}] [Fintype Y.Curve]
    (y : (S.Circle ⊕ T.Circle ⊕ Y.Seam) ⊕ Y.Region → ZMod 2)
    (x : Y.Region ⊕ S.EndCycle ⊕ T.EndCycle → ZMod 2) :
    ∑ e : Y.Incidence ⊕ Y.Curve, Y.vertexMap y e * Y.faceMap x e = 0 := by
  classical
  have := Fintype.ofFinite S.Sink
  have := Fintype.ofFinite T.Sink
  have := Fintype.ofFinite Y.Seam
  let h : Y.Seam → ZMod 2 := fun z => y (inl (inr (inr z))) *
    (x (inl (Y.regionOf (inr (inr (z, true))))) + x (inl (Y.regionOf (inr (inr (z, false))))))
  -- a mark sees its disc twice, which cancels
  have pair : ∀ (w : ZMod 2) (z : Y.Seam), ∑ b : Bool, y (inl (inr (inr z))) *
      (w + x (inl (Y.regionOf (inr (inr (z, b)))))) = h z := fun w z => by
    rw [Fintype.sum_bool, ← mul_add, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  have lower : ∑ z : S.Source × Bool, Y.vertexMap y (inl (inl (inl z))) *
      Y.faceMap x (inl (inl (inl z))) = ∑ m : S.Mark, h (Y.seamOf (inl m)) := by
    simp only [vertexMap, faceMap, sumAt, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply,
      add_mul, Finset.sum_add_distrib, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => pair _ _
    · have e : ∀ z : S.Source × Bool,
          x (inr (inl (Quot.mk _ (inr (inl z.1))))) +
              x (inl (Y.regionOf (inr (inr (Y.seamOf (inl (inl z.1)), z.2))))) =
            x (inr (inl (Quot.mk _ (inr (inr (S.interval z).1))))) + x (inl (Y.regionOf
              (inr (inr (Y.seamOf (inl (inr (S.interval z).1)), (S.interval z).2))))) := fun z =>
        congrArg₂ (· + ·) (congrArg (fun c => x (inr (inl c))) (Quot.sound ⟨z, rfl, rfl⟩))
          (congrArg (fun r => x (inl r)) (Y.regionOf_step _ _ (.inl ⟨z, rfl, rfl⟩)))
      simp only [e]
      rw [Equiv.sum_comp S.interval (fun w : S.Sink × Bool => y (inl (inr (inr (Y.seamOf
        (inl (inr w.1)))))) * (x (inr (inl (Quot.mk _ (inr (inr w.1))))) +
          x (inl (Y.regionOf (inr (inr (Y.seamOf (inl (inr w.1)), w.2))))))), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => pair _ _
  have upper : ∑ z : T.Source × Bool, Y.vertexMap y (inl (inl (inr z))) *
      Y.faceMap x (inl (inl (inr z))) = ∑ m : T.Mark, h (Y.seamOf (inr m)) := by
    simp only [vertexMap, faceMap, sumAt, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply,
      add_mul, Finset.sum_add_distrib, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => pair _ _
    · have e : ∀ z : T.Source × Bool,
          x (inr (inr (Quot.mk _ (inr (inl z.1))))) +
              x (inl (Y.regionOf (inr (inr (Y.seamOf (inr (inl z.1)), z.2))))) =
            x (inr (inr (Quot.mk _ (inr (inr (T.interval z).1))))) + x (inl (Y.regionOf
              (inr (inr (Y.seamOf (inr (inr (T.interval z).1)), (T.interval z).2))))) := fun z =>
        congrArg₂ (· + ·) (congrArg (fun c => x (inr (inr c))) (Quot.sound ⟨z, rfl, rfl⟩))
          (congrArg (fun r => x (inl r)) (Y.regionOf_step _ _ (.inr ⟨z, rfl, rfl⟩)))
      simp only [e]
      rw [Equiv.sum_comp T.interval (fun w : T.Sink × Bool => y (inl (inr (inr (Y.seamOf
        (inr (inr w.1)))))) * (x (inr (inr (Quot.mk _ (inr (inr w.1))))) +
          x (inl (Y.regionOf (inr (inr (Y.seamOf (inr (inr w.1)), w.2))))))), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => pair _ _
  -- every seam has no end or two
  have ends : ∑ m : EndMark S T, h (Y.seamOf m) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ Y.seamOf]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2], Finset.sum_const]
    rcases Y.seam_ends z with hz | ⟨a, b, ha, hb, hz⟩
    · rw [Finset.filter_false_of_mem fun m _ => hz m]
      simp
    · rw [show Finset.univ.filter (fun m => Y.seamOf m = z) = {a, b} by ext m; simp [hz],
        Finset.card_pair (by rintro rfl; simp [ha] at hb), two_nsmul, CharTwo.add_self_eq_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, lower, upper,
    ← Fintype.sum_sum_type (f := fun m => h (Y.seamOf m)), ends]
  simp [vertexMap, faceMap, sumAt]

/-- With discs on the cycles of its ends, a surface has at most twice as great an Euler
characteristic as it has components. -/
theorem eulerChar_add_le :
    Y.eulerChar + Nat.card S.EndCycle + Nat.card T.EndCycle ≤ 2 * (Nat.card Y.Component : ℤ) := by
  classical
  have := Fintype.ofFinite S.Source
  have := Fintype.ofFinite T.Source
  have := Fintype.ofFinite S.Circle
  have := Fintype.ofFinite T.Circle
  have := Fintype.ofFinite Y.Seam
  have := Fintype.ofFinite Y.Region
  have := Fintype.ofFinite Y.Curve
  have := Fintype.ofFinite Y.Component
  have := Fintype.ofFinite S.EndCycle
  have := Fintype.ofFinite T.EndCycle
  have := Fintype.ofFinite {z : Y.Seam // ∀ m, Y.seamOf m ≠ z}
  have h1 := card_le_finrank_range_add Y.vertexMap _ Y.exists_of_vertexMap_eq_zero
  have h2 := card_le_finrank_range_add Y.faceMap _ Y.exists_of_faceMap_eq_zero
  have h3 := finrank_range_add_le Y.vertexMap Y.faceMap Y.sum_vertexMap_mul_faceMap
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 h2 h3
  -- the seams are the closed ones and one arc at each entry
  have hseam : Fintype.card Y.Seam = Fintype.card {z : Y.Seam // ∀ m, Y.seamOf m ≠ z} +
      Nat.card {m : EndMark S T // m.isEntry = true} := by
    have hc : Nat.card {m : EndMark S T // m.isEntry = true} =
        Nat.card {z : Y.Seam // ¬∀ m, Y.seamOf m ≠ z} := by
      refine Nat.card_eq_of_bijective
        (fun m => ⟨Y.seamOf m.1, fun h => h m.1 rfl⟩) ⟨?_, ?_⟩
      · rintro ⟨m, hm⟩ ⟨m', hm'⟩ h
        have h : Y.seamOf m = Y.seamOf m' := congrArg Subtype.val h
        rcases Y.seam_ends (Y.seamOf m) with hz | ⟨a, b, -, hb, hz⟩
        · exact absurd rfl (hz m)
        · refine Subtype.ext ?_
          rcases (hz m).1 rfl with rfl | rfl <;> rcases (hz m').1 h.symm with rfl | rfl <;>
            simp_all
      · rintro ⟨z, hz⟩
        rcases Y.seam_ends z with hz' | ⟨a, b, ha, -, hz'⟩
        · exact absurd hz' hz
        · exact ⟨⟨a, ha⟩, Subtype.ext ((hz' a).2 (.inl rfl))⟩
    rw [hc, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le fun z : Y.Seam => ∀ m, Y.seamOf m ≠ z
    omega
  have hA := natCard_entry (S := S) (T := T)
  rw [← S.natCard_source] at hA
  -- a region is at most a sphere less its curves
  have hcurve : Nat.card Y.Curve ≤ ∑ r, Nat.card (Y.BoundaryCurve r) := by
    have : ∀ r, Finite (Y.BoundaryCurve r) := fun r =>
      Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    rw [← Nat.card_sigma]
    refine Nat.card_le_card_of_surjective
      (fun p : Σ r, Y.BoundaryCurve r => Quot.lift (fun a : {a // Y.regionOf a = p.1} =>
        (Quot.mk _ a.1 : Y.Curve)) (fun _ _ h => Quot.sound h) p.2) fun q => ?_
    induction q using Quot.ind with
    | mk p => exact ⟨⟨Y.regionOf p, Quot.mk _ ⟨p, rfl⟩⟩, rfl⟩
  have heuler : ∑ r, Y.euler r + ∑ r, (Nat.card (Y.BoundaryCurve r) : ℤ) ≤
      2 * (Fintype.card Y.Region : ℤ) := by
    rw [← Finset.sum_add_distrib, Fintype.card, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    obtain ⟨g, hg⟩ := Y.exists_genus r
    simp only [DisorientedSurface.BoundaryCurve] at *
    omega
  replace hcurve : (Nat.card Y.Curve : ℤ) ≤ ∑ r, (Nat.card (Y.BoundaryCurve r) : ℤ) := by
    exact_mod_cast hcurve
  rw [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype]
  simp only [Nat.card_eq_fintype_card] at hA hseam hcurve ⊢
  omega

end DisorientedSurface

end ClarkMorrisonWalker

/-
The two-chart complex of a line glued by a unit, and its lattice family.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic

/-!
# A line on two affine sets of places

For affine sets `A₀`, `A₁` covering all places and a unit `t` on their intersection, the kernel
and the cokernel of `(a, b) ↦ a - t b` on the functions regular on `A₀` and `A₁` are `H0` and `H1`
of the lattice family that is standard on `A₀` and `t` times standard off it.

## Main results

* `CurveField.kerGlueEquiv`, `CurveField.cokerGlueEquiv`.
-/

noncomputable section

universe u

open AlgebraicSet CategoryTheory BunUnipotent

namespace CurveField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (A₀ A₁ : Set (Place k K)) (t : regularOn (k := k) (A₀ ∩ A₁))

open scoped Classical in
/-- The lattice family of the glued line: standard on `A₀`, `t` times standard off `A₀`. -/
def glueFamily (x : Place k K) : Submodule k K :=
  if x ∈ A₀ then regular x else (regular x).map (LinearMap.mulLeft k (t : K))

/-- Membership on the first chart. -/
theorem mem_glueFamily_of_mem {x : Place k K} (hx : x ∈ A₀) {f : K} :
    f ∈ glueFamily A₀ A₁ t x ↔ f ∈ x.ring := by
  simp [glueFamily, hx]

/-- Membership off the first chart. -/
theorem mem_glueFamily_of_notMem {x : Place k K} (hx : x ∉ A₀) (ht : (t : K) ≠ 0) {f : K} :
    f ∈ glueFamily A₀ A₁ t x ↔ (t : K)⁻¹ * f ∈ x.ring := by
  simp only [glueFamily, hx, if_false, Submodule.mem_map, mem_regular, LinearMap.mulLeft_apply]
  refine ⟨?_, fun h => ⟨_, h, mul_inv_cancel_left₀ ht f⟩⟩
  rintro ⟨g, hg, rfl⟩
  rwa [inv_mul_cancel_left₀ ht]

/-- The difference map of the glued line. -/
def glueDifference : (regularOn (k := k) A₀ × regularOn (k := k) A₁) →ₗ[k]
    regularOn (k := k) (A₀ ∩ A₁) :=
  lineDifference (R₀ := CommAlgCat.of k (regularOn (k := k) A₀))
    (R₁ := CommAlgCat.of k (regularOn (k := k) A₁))
    (R := CommAlgCat.of k (regularOn (k := k) (A₀ ∩ A₁)))
    (CommAlgCat.ofHom (Subalgebra.inclusion (regularOn_anti Set.inter_subset_left)))
    (CommAlgCat.ofHom (Subalgebra.inclusion (regularOn_anti Set.inter_subset_right))) t

/-- The value of the difference map. -/
@[simp]
theorem coe_glueDifference (p : regularOn (k := k) A₀ × regularOn (k := k) A₁) :
    ((glueDifference A₀ A₁ t p : regularOn (k := k) (A₀ ∩ A₁)) : K) =
      (p.1 : K) - (t : K) * (p.2 : K) := by
  simp [glueDifference, lineDifference, sub_eq_add_neg]

variable {A₀ A₁ t}

/-- The kernel is the space of sections of the family. -/
def kerGlueEquiv (hcov : A₀ ∪ A₁ = Set.univ)
    (ht : ∀ x ∈ A₀ ∩ A₁, (t : K)⁻¹ ∈ x.ring) (ht0 : (t : K) ≠ 0) :
    LinearMap.ker (glueDifference A₀ A₁ t) ≃ₗ[k] H0 (glueFamily A₀ A₁ t) where
  toFun p := ⟨(p.1.1 : K), by
    have he : (p.1.1 : K) = (t : K) * p.1.2 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 p.2)
      rwa [coe_glueDifference, ZeroMemClass.coe_zero, sub_eq_zero] at this
    rw [H0, Submodule.mem_iInf]
    intro x
    by_cases hx : x ∈ A₀
    · exact (mem_glueFamily_of_mem _ _ _ hx).2 (p.1.1.2 x hx)
    · have hx1 : x ∈ A₁ := (hcov.ge (Set.mem_univ x)).resolve_left hx
      rw [mem_glueFamily_of_notMem _ _ _ hx ht0, he, inv_mul_cancel_left₀ ht0]
      exact p.1.2.2 x hx1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨(⟨f, fun x hx => (mem_glueFamily_of_mem _ _ _ hx).1 (Submodule.mem_iInf _ |>.1 f.2 x)⟩,
      ⟨(t : K)⁻¹ * f, fun x hx => by
        by_cases h0 : x ∈ A₀
        · exact mul_mem (ht x ⟨h0, hx⟩)
            ((mem_glueFamily_of_mem _ _ _ h0).1 (Submodule.mem_iInf _ |>.1 f.2 x))
        · exact (mem_glueFamily_of_notMem _ _ _ h0 ht0).1 (Submodule.mem_iInf _ |>.1 f.2 x)⟩), by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [coe_glueDifference, mul_inv_cancel_left₀ ht0, sub_self]
    rfl⟩
  left_inv p := by
    have he : (p.1.1 : K) = (t : K) * p.1.2 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 p.2)
      rwa [coe_glueDifference, ZeroMemClass.coe_zero, sub_eq_zero] at this
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    show (t : K)⁻¹ * _ = _
    rw [he, inv_mul_cancel_left₀ ht0]
  right_inv _ := rfl

open scoped Classical in
/-- The adele of a function on the intersection: zero on the first chart. -/
def glueAdele (a : regularOn (k := k) (A₀ ∩ A₁)) : Place k K → K :=
  fun x => if x ∈ A₀ then 0 else a

/-- It is an adele. -/
theorem glueAdele_mem_adeles (h₀ : IsAffineSet A₀) (a : regularOn (k := k) (A₀ ∩ A₁)) :
    glueAdele a ∈ adeles (glueFamily A₀ A₁ t) := by
  refine mem_adeles.2 (h₀.finite_compl.subset fun x hx hx0 => hx ?_)
  simp [glueAdele, hx0]

/-- The map to the first cohomology of the family. -/
def toH1 (h₀ : IsAffineSet A₀) :
    regularOn (k := k) (A₀ ∩ A₁) →ₗ[k] H1 (glueFamily A₀ A₁ t) :=
  Submodule.mkQ _ ∘ₗ
    { toFun := fun a => ⟨glueAdele a, glueAdele_mem_adeles h₀ a⟩
      map_add' := fun a b => by
        refine Subtype.ext (funext fun x => ?_)
        by_cases hx : x ∈ A₀ <;> simp [glueAdele, hx]
      map_smul' := fun c a => by
        refine Subtype.ext (funext fun x => ?_)
        by_cases hx : x ∈ A₀ <;> simp [glueAdele, hx] }

/-- The functions that die in the first cohomology are the differences. -/
theorem ker_toH1 (h₀ : IsAffineSet A₀) (hcov : A₀ ∪ A₁ = Set.univ)
    (ht : ∀ x ∈ A₀ ∩ A₁, (t : K)⁻¹ ∈ x.ring) (ht0 : (t : K) ≠ 0) :
    LinearMap.ker (toH1 (t := t) h₀) = LinearMap.range (glueDifference A₀ A₁ t) := by
  classical
  ext a
  rw [LinearMap.mem_ker, toH1, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, principalPart]
  constructor
  · intro h
    obtain ⟨b, hb, _, ⟨v, rfl⟩, hbv⟩ := Submodule.mem_sup.1 h
    rw [mem_boundedAdeles] at hb
    have hbx (x : Place k K) : b x + v = glueAdele a x := congrFun hbv x
    have hv : ∀ x ∈ A₀, v ∈ x.ring := fun x hx => by
      have := hbx x
      rw [glueAdele, if_pos hx, add_eq_zero_iff_eq_neg] at this
      have hn := (mem_glueFamily_of_mem _ _ _ hx).1 (hb x)
      rw [this] at hn
      simpa using neg_mem hn
    have hw : ∀ x ∈ A₁, (t : K)⁻¹ * ((a : K) - v) ∈ x.ring := fun x hx => by
      by_cases h0 : x ∈ A₀
      · exact mul_mem (ht x ⟨h0, hx⟩) (sub_mem (a.2 x ⟨h0, hx⟩) (hv x h0))
      · have := hbx x
        rw [glueAdele, if_neg h0] at this
        rw [← this, add_sub_cancel_right]
        exact (mem_glueFamily_of_notMem _ _ _ h0 ht0).1 (hb x)
    refine ⟨(⟨v, hv⟩, -⟨_, hw⟩), Subtype.ext ?_⟩
    rw [coe_glueDifference]
    show v - (t : K) * -((t : K)⁻¹ * ((a : K) - v)) = a
    rw [mul_neg, mul_inv_cancel_left₀ ht0]
    ring
  · rintro ⟨⟨p, q⟩, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, mem_boundedAdeles.2 fun x => ?_, _, ⟨p, rfl⟩,
      sub_add_cancel _ _⟩
    by_cases h0 : x ∈ A₀
    · simp only [Pi.sub_apply, diag_apply]
      rw [mem_glueFamily_of_mem _ _ _ h0]
      simpa [glueAdele, h0] using p.2 x h0
    · simp only [Pi.sub_apply, diag_apply]
      rw [mem_glueFamily_of_notMem _ _ _ h0 ht0]
      simp [glueAdele, h0, ht0]
      exact q.2 x ((hcov.ge (Set.mem_univ x)).resolve_left h0)

/-- Strong approximation on both charts: every class comes from the intersection. -/
theorem toH1_surjective [IsAlgClosed k] [IsCurveField k K] (h₀ : IsAffineSet A₀)
    (h₁ : IsAffineSet A₁) (hcov : A₀ ∪ A₁ = Set.univ) (ht0 : (t : K) ≠ 0) :
    Function.Surjective (toH1 (t := t) h₀) := by
  classical
  intro c
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [mem_adeles] at hb
  obtain ⟨v, hv⟩ := h₀.exists_sub_mem b (hb.subset fun x hx h => hx.2
    ((mem_glueFamily_of_mem _ _ _ hx.1).1 h))
  obtain ⟨w, hw⟩ := h₁.exists_sub_mem (fun x => if x ∈ A₀ then 0 else (t : K)⁻¹ * (b x - v))
    (h₀.finite_compl.subset fun x hx hx0 => hx.2 (by simp [hx0]))
  refine ⟨⟨(t : K) * w, fun x hx => mul_mem (t.2 x hx)
    (by simpa [hx.1] using hw x hx.2)⟩, ?_⟩
  rw [toH1, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, principalPart]
  refine Submodule.mem_sup.2 ⟨_, mem_boundedAdeles.2 fun x => ?_, _, ⟨-v, rfl⟩,
    sub_add_cancel _ _⟩
  by_cases h0 : x ∈ A₀
  · simp only [Pi.sub_apply, diag_apply]
    rw [mem_glueFamily_of_mem _ _ _ h0]
    simpa [glueAdele, h0, sub_eq_add_neg, add_comm] using hv x h0
  · simp only [Pi.sub_apply, diag_apply]
    rw [mem_glueFamily_of_notMem _ _ _ h0 ht0]
    have := hw x ((hcov.ge (Set.mem_univ x)).resolve_left h0)
    rw [if_neg h0] at this
    convert this using 1
    simp [glueAdele, h0]
    field_simp
    ring

/-- The cokernel is the first cohomology of the family. -/
def cokerGlueEquiv [IsAlgClosed k] [IsCurveField k K] (h₀ : IsAffineSet A₀) (h₁ : IsAffineSet A₁)
    (hcov : A₀ ∪ A₁ = Set.univ) (ht : ∀ x ∈ A₀ ∩ A₁, (t : K)⁻¹ ∈ x.ring) (ht0 : (t : K) ≠ 0) :
    ((regularOn (k := k) (A₀ ∩ A₁)) ⧸ LinearMap.range (glueDifference A₀ A₁ t)) ≃ₗ[k]
      H1 (glueFamily A₀ A₁ t) :=
  (Submodule.quotEquivOfEq _ _ (ker_toH1 h₀ hcov ht ht0).symm).trans
    ((toH1 (t := t) h₀).quotKerEquivOfSurjective (toH1_surjective h₀ h₁ hcov ht0))

end CurveField

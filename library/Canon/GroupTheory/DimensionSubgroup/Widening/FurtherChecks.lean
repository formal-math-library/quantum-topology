import Canon.GroupTheory.DimensionSubgroup

noncomputable section

namespace DimensionQuotient

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The two commutators minus `1`, in the group ring: with `E = (g-1)(h-1) - (h-1)(g-1)` and
`w = g⁻¹h⁻¹`, one has `ghg⁻¹h⁻¹ - 1 = E w` and `g⁻¹h⁻¹gh - 1 = w E`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem commutator_sub_one (g h : G) :
    MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
        ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
          (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) *
          MonoidAlgebra.of R G (g⁻¹ * h⁻¹) ∧
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) - 1 =
        MonoidAlgebra.of R G (g⁻¹ * h⁻¹) *
          ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
            (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) := by
  have e1 : MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) =
      MonoidAlgebra.of R G g * MonoidAlgebra.of R G h * MonoidAlgebra.of R G (g⁻¹ * h⁻¹) := by
    rw [← map_mul, ← map_mul, mul_assoc (g * h)]
  have e2 : MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) =
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹) * MonoidAlgebra.of R G g * MonoidAlgebra.of R G h := by
    rw [← map_mul, ← map_mul]
  have e3 : MonoidAlgebra.of R G h * MonoidAlgebra.of R G g *
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, show h * g * (g⁻¹ * h⁻¹) = 1 by group, map_one]
  have e4 : MonoidAlgebra.of R G (g⁻¹ * h⁻¹) * MonoidAlgebra.of R G h *
      MonoidAlgebra.of R G g = 1 := by
    rw [← map_mul, ← map_mul, show g⁻¹ * h⁻¹ * h * g = 1 by group, map_one]
  constructor
  · rw [e1, show ∀ a b w : MonoidAlgebra R G, a * b * w - 1 =
        ((a - 1) * (b - 1) - (b - 1) * (a - 1)) * w + (b * a * w - 1) by
      intros; noncomm_ring, e3, sub_self, add_zero]
  · rw [e2, show ∀ a b w : MonoidAlgebra R G, w * a * b - 1 =
        w * ((a - 1) * (b - 1) - (b - 1) * (a - 1)) + (w * b * a - 1) by
      intros; noncomm_ring, e4, sub_self, add_zero]

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, the commutator `ghg⁻¹h⁻¹` of the source's footnote 1
lies in `D_{p+q}(G, R)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem commutator_mem (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    g * h * g⁻¹ * h⁻¹ ∈ dimensionSubgroup R G (p + q : ℕ+) := by
  rw [mem_dimensionSubgroup] at hg hh ⊢
  rw [PNat.add_coe, (commutator_sub_one R g h).1]
  refine Ideal.mul_mem_right _ _ (sub_mem ?_ ?_)
  · exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) _ _ ▸
      Ideal.mul_mem_mul hg hh
  · rw [add_comm (p : ℕ)]
    exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) _ _ ▸
      Ideal.mul_mem_mul hh hg

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, the commutator `g⁻¹h⁻¹gh` displayed in the source
lies in `D_{p+q}(G, R)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem inv_commutator_mem (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q : ℕ+) := by
  rw [mem_dimensionSubgroup] at hg hh ⊢
  rw [PNat.add_coe, (commutator_sub_one R g h).2]
  refine Ideal.mul_mem_left _ _ (sub_mem ?_ ?_)
  · exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) _ _ ▸
      Ideal.mul_mem_mul hg hh
  · rw [add_comm (p : ℕ)]
    exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) _ _ ▸
      Ideal.mul_mem_mul hh hg

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, `p, q ≥ 1`, the classes of `ghg⁻¹h⁻¹` (the source's
footnote 1) and of `g⁻¹h⁻¹gh` (the source's display) in `D_{p+q}(G, R) / D_{p+q+1}(G, R)` are
equal: their difference in the group ring is `E(w-1) - (w-1)E` with
`E = (g-1)(h-1) - (h-1)(g-1) ∈ J^{p+q}` and `w = g⁻¹h⁻¹`, `w - 1 ∈ J`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem mk_commutator_eq_mk_inv_commutator (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, commutator_mem R p q hg hh⟩ :
        DimensionQuotient R G (p + q : ℕ+)) =
      QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, inv_commutator_mem R p q hg hh⟩ := by
  have hmul {a b c : ℕ} {x y : MonoidAlgebra R G}
      (hx : x ∈ MonoidAlgebra.augmentationIdeal R G ^ a)
      (hy : y ∈ MonoidAlgebra.augmentationIdeal R G ^ b) (h : c ≤ a + b) :
      x * y ∈ MonoidAlgebra.augmentationIdeal R G ^ c :=
    Ideal.pow_le_pow_right h (Ideal.IsTwoSided.pow_add
      (I := MonoidAlgebra.augmentationIdeal R G) a b ▸ Ideal.mul_mem_mul hx hy)
  rw [mem_dimensionSubgroup] at hg hh
  have hE : (MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
      (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1) ∈
        MonoidAlgebra.augmentationIdeal R G ^ ((p : ℕ) + q) :=
    sub_mem (hmul hg hh le_rfl) (hmul hh hg (by omega))
  have hw : MonoidAlgebra.of R G (g⁻¹ * h⁻¹) - 1 ∈ MonoidAlgebra.augmentationIdeal R G ^ 1 := by
    rw [Submodule.pow_one, RingHom.mem_ker]
    simp
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_dimensionSubgroup]
  show MonoidAlgebra.of R G ((g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h)) - 1 ∈ _
  rw [show MonoidAlgebra.of R G ((g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h)) - 1 =
      MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹)⁻¹ *
        ((MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) - 1) -
          (MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1)) by
    rw [sub_sub_sub_cancel_right, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one],
    (commutator_sub_one R g h).1, (commutator_sub_one R g h).2, PNat.add_coe]
  refine Ideal.mul_mem_left _ _ ?_
  rw [show ∀ e w : MonoidAlgebra R G, w * e - e * w = (w - 1) * e - e * (w - 1) by
    intros; noncomm_ring]
  exact sub_mem (hmul hw hE (by omega)) (hmul hE hw le_rfl)

/-- The `(p, q)`-component `DimensionQuotient.bracket` of the bracket `DimensionGraded.bracket`
on `D(G, R)`, built from the commutator `ghg⁻¹h⁻¹` of the source's footnote 1, sends the classes
of `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)` to the class of the commutator `g⁻¹h⁻¹gh` displayed in
the source. For the source's `D(G)` take `R = ℤ`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem bracket_ofMul_mk_ofMul_mk (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    DimensionQuotient.bracket R G p q
        (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩ : DimensionQuotient R G p))
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩ : DimensionQuotient R G q)) =
      Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, inv_commutator_mem R p q hg hh⟩ :
        DimensionQuotient R G (p + q : ℕ+)) :=
  congrArg Additive.ofMul (mk_commutator_eq_mk_inv_commutator R p q hg hh)

end DimensionQuotient

end

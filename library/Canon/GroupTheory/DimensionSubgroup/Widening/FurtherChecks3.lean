import Canon.GroupTheory.DimensionSubgroup

noncomputable section

namespace DimensionSubgroupFurtherChecks3

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

/-- `J^a J^b ⊆ J^c` for `c ≤ a + b`, `J` the augmentation ideal of `R[G]`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem mul_mem_pow {a b c : ℕ} {x y : MonoidAlgebra R G}
    (hx : x ∈ MonoidAlgebra.augmentationIdeal R G ^ a)
    (hy : y ∈ MonoidAlgebra.augmentationIdeal R G ^ b) (h : c ≤ a + b) :
    x * y ∈ MonoidAlgebra.augmentationIdeal R G ^ c :=
  Ideal.pow_le_pow_right h (Ideal.IsTwoSided.pow_add
    (I := MonoidAlgebra.augmentationIdeal R G) a b ▸ Ideal.mul_mem_mul hx hy)

/-- `w - 1` lies in the augmentation ideal `J = J^1` for every `w ∈ G`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 350.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem of_sub_one_mem_pow_one (w : G) :
    MonoidAlgebra.of R G w - 1 ∈ MonoidAlgebra.augmentationIdeal R G ^ 1 := by
  rw [Submodule.pow_one, RingHom.mem_ker, map_sub, MonoidAlgebra.lift_of, MonoidHom.one_apply,
    map_one (MonoidAlgebra.lift R R G 1), sub_self]

/-- With `E = (g-1)(h-1) - (h-1)(g-1)` and `w = g⁻¹h⁻¹` in `R[G]`,
`ghg⁻¹h⁻¹ - 1 = E w` and `g⁻¹h⁻¹gh - 1 = w E`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem commutators_sub_one (g h : G) :
    MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
        ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
          (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) *
          MonoidAlgebra.of R G (g⁻¹ * h⁻¹) ∧
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) - 1 =
        MonoidAlgebra.of R G (g⁻¹ * h⁻¹) *
          ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
            (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) := by
  have hba : MonoidAlgebra.of R G h * MonoidAlgebra.of R G g *
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, show h * g * (g⁻¹ * h⁻¹) = 1 by group, map_one]
  have hwba : MonoidAlgebra.of R G (g⁻¹ * h⁻¹) * MonoidAlgebra.of R G h *
      MonoidAlgebra.of R G g = 1 := by
    rw [← map_mul, ← map_mul, show g⁻¹ * h⁻¹ * h * g = 1 by group, map_one]
  constructor
  · rw [show g * h * g⁻¹ * h⁻¹ = g * h * (g⁻¹ * h⁻¹) by group, map_mul, map_mul,
      show ∀ a b w : MonoidAlgebra R G, a * b * w - 1 =
        ((a - 1) * (b - 1) - (b - 1) * (a - 1)) * w + (b * a * w - 1) by
      intros; noncomm_ring, hba, sub_self, add_zero]
  · rw [map_mul, map_mul, show ∀ a b w : MonoidAlgebra R G, w * a * b - 1 =
        w * ((a - 1) * (b - 1) - (b - 1) * (a - 1)) + (w * b * a - 1) by
      intros; noncomm_ring, hwba, sub_self, add_zero]

/-- For `g ∈ D_p(G, R)`, `h ∈ D_q(G, R)`, `(g-1)(h-1) - (h-1)(g-1) ∈ J^{p+q}`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem lieCommutator_mem {p q : ℕ} {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    (MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
        (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1) ∈
      MonoidAlgebra.augmentationIdeal R G ^ (p + q) :=
  sub_mem (mul_mem_pow hg hh le_rfl) (mul_mem_pow hh hg (Nat.add_comm p q).le)

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, the footnote's commutator `ghg⁻¹h⁻¹` lies in
`D_{p+q}(G, R)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem commutator_mem (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    g * h * g⁻¹ * h⁻¹ ∈ dimensionSubgroup R G (p + q : ℕ+) := by
  rw [mem_dimensionSubgroup, PNat.add_coe, (commutators_sub_one g h).1]
  exact Ideal.mul_mem_right _ _ (lieCommutator_mem hg hh)

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, the printed commutator `g⁻¹h⁻¹gh` lies in
`D_{p+q}(G, R)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem printedCommutator_mem (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q : ℕ+) := by
  rw [mem_dimensionSubgroup, PNat.add_coe, (commutators_sub_one g h).2]
  exact Ideal.mul_mem_left _ _ (lieCommutator_mem hg hh)

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, the classes of `ghg⁻¹h⁻¹` and of the printed
`g⁻¹h⁻¹gh` in `D_{p+q}(G, R) / D_{p+q+1}(G, R)` are equal.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem mk_commutator_eq_mk_printedCommutator (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, commutator_mem p q hg hh⟩ :
        DimensionQuotient R G (p + q : ℕ+)) =
      QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, printedCommutator_mem p q hg hh⟩ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_dimensionSubgroup]
  show MonoidAlgebra.of R G ((g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h)) - 1 ∈ _
  rw [show MonoidAlgebra.of R G ((g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h)) - 1 =
      MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹)⁻¹ *
        ((MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) - 1) -
          (MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1)) by
      rw [sub_sub_sub_cancel_right, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one],
    (commutators_sub_one g h).1, (commutators_sub_one g h).2, PNat.add_coe,
    show ∀ e w : MonoidAlgebra R G, w * e - e * w = (w - 1) * e - e * (w - 1) by
      intros; noncomm_ring]
  exact Ideal.mul_mem_left _ _ (sub_mem
    (mul_mem_pow (of_sub_one_mem_pow_one _) (lieCommutator_mem hg hh) (Nat.add_comm _ _).le)
    (mul_mem_pow (lieCommutator_mem hg hh) (of_sub_one_mem_pow_one _) le_rfl))

/-- The `(p, q)`-component `DimensionQuotient.bracket R G p q` sends the classes of
`g ∈ D_p(G, R)` and `h ∈ D_q(G, R)` to the class of the footnote's commutator `ghg⁻¹h⁻¹`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem bracket_mk_mk (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    DimensionQuotient.bracket R G p q
        (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩ : DimensionQuotient R G p))
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩ : DimensionQuotient R G q)) =
      Additive.ofMul (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, commutator_mem p q hg hh⟩ :
        DimensionQuotient R G (p + q : ℕ+)) :=
  rfl

/-- On homogeneous elements the bracket `DimensionGraded.bracket R G` of `D(G, R)` is its
`(p, q)`-component: for `x` of degree `p` and `y` of degree `q` it is
`DimensionQuotient.bracket R G p q x y`, placed in degree `p + q`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionGraded.bracket_of_of (p q : ℕ+) (x : Additive (DimensionQuotient R G p))
    (y : Additive (DimensionQuotient R G q)) :
    DimensionGraded.bracket R G
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) p x)
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) q y) =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q)
        (DimensionQuotient.bracket R G p q x y) := by
  rw [DimensionGraded.bracket, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply,
    DirectSum.toAddMonoid_of]
  rfl

/-- The source's case `R = ℤ`: in `D(G) = DimensionGraded ℤ G` the bracket `⁅·, ·⁆` of the class
of `g ∈ D_p(G)` in degree `p` and the class of `h ∈ D_q(G)` in degree `q` is the class of the
printed commutator `g⁻¹h⁻¹gh` in degree `p + q`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.1, p. 351.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionGraded.bracket_of_mk_of_mk_int (p q : ℕ+) {G : Type*} [Group G] {g h : G}
    (hg : g ∈ dimensionSubgroup ℤ G p) (hh : h ∈ dimensionSubgroup ℤ G q) :
    ⁅(DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) p
        (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩)) : DimensionGraded ℤ G),
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) q
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩))⁆ =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) (p + q)
        (Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h,
          printedCommutator_mem p q hg hh⟩)) :=
  (DimensionGraded.bracket_of_of p q _ _).trans
    (congrArg (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) (p + q))
      ((bracket_mk_mk p q hg hh).trans
        (congrArg Additive.ofMul (mk_commutator_eq_mk_printedCommutator p q hg hh))))

end DimensionSubgroupFurtherChecks3

end

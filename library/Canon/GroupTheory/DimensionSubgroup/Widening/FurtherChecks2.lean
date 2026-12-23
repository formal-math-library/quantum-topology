import Canon.GroupTheory.DimensionSubgroup

noncomputable section

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

/-- The commutator `ghg⁻¹h⁻¹` of `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)` lies in `D_{p+q}(G, R)`, since
`ghg⁻¹h⁻¹ - 1 = ((g - 1)(h - 1) - (h - 1)(g - 1)) g⁻¹h⁻¹`.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem commutator_mem_dimensionSubgroup {p q : ℕ} {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    g * h * g⁻¹ * h⁻¹ ∈ dimensionSubgroup R G (p + q) := by
  rw [mem_dimensionSubgroup] at hg hh ⊢
  have e2 : MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
      ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
        (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) *
          MonoidAlgebra.of R G (g⁻¹ * h⁻¹) := by
    rw [show MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
        MonoidAlgebra.of R G g * MonoidAlgebra.of R G h * MonoidAlgebra.of R G (g⁻¹ * h⁻¹) -
          MonoidAlgebra.of R G h * MonoidAlgebra.of R G g * MonoidAlgebra.of R G (g⁻¹ * h⁻¹) by
        simp only [← map_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, map_one]]
    noncomm_ring
  rw [e2]
  refine Ideal.mul_mem_right _ _ (sub_mem ?_ ?_)
  · exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) p q ▸
      Ideal.mul_mem_mul hg hh
  · rw [add_comm]
    exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) q p ▸
      Ideal.mul_mem_mul hh hg

/-- The printed commutator `g⁻¹h⁻¹gh` of `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)` lies in
`D_{p+q}(G, R)`: it is the conjugate of `ghg⁻¹h⁻¹` by `g⁻¹h⁻¹`, and `D_{p+q}(G, R)` is normal.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem inv_commutator_mem_dimensionSubgroup {p q : ℕ} {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q) := by
  have hc := (dimensionSubgroup.normal R G (p + q)).conj_mem _
    (commutator_mem_dimensionSubgroup hg hh) (g⁻¹ * h⁻¹)
  convert hc using 1
  group

/-- For `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)`, the footnote's commutator `ghg⁻¹h⁻¹` and the printed
commutator `g⁻¹h⁻¹gh` have the same class in `D_{p+q}(G, R) / D_{p+q+1}(G, R)`.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionQuotient.mk_commutator_eq_mk_printed_commutator {p q : ℕ} {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, commutator_mem_dimensionSubgroup hg hh⟩ :
      DimensionQuotient R G (p + q)) =
      QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, inv_commutator_mem_dimensionSubgroup hg hh⟩ := by
  have key {n : ℕ} {c : G} (w : G) (hc : c ∈ dimensionSubgroup R G n) :
      c⁻¹ * (w * c * w⁻¹) ∈ dimensionSubgroup R G (n + 1) := by
    rw [mem_dimensionSubgroup] at hc ⊢
    have hw : MonoidAlgebra.of R G w - 1 ∈ MonoidAlgebra.augmentationIdeal R G ^ 1 := by
      rw [Submodule.pow_one, RingHom.mem_ker]; simp
    have e : MonoidAlgebra.of R G (c⁻¹ * (w * c * w⁻¹)) - 1 =
        MonoidAlgebra.of R G c⁻¹ * ((MonoidAlgebra.of R G w - 1) * (MonoidAlgebra.of R G c - 1) -
          (MonoidAlgebra.of R G c - 1) * (MonoidAlgebra.of R G w - 1)) *
            MonoidAlgebra.of R G w⁻¹ := by
      rw [show (MonoidAlgebra.of R G w - 1) * (MonoidAlgebra.of R G c - 1) -
          (MonoidAlgebra.of R G c - 1) * (MonoidAlgebra.of R G w - 1) =
            MonoidAlgebra.of R G w * MonoidAlgebra.of R G c -
              MonoidAlgebra.of R G c * MonoidAlgebra.of R G w by noncomm_ring,
        mul_sub, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        show c⁻¹ * (c * w) * w⁻¹ = 1 by group, map_one,
        show c⁻¹ * (w * c) * w⁻¹ = c⁻¹ * (w * c * w⁻¹) by group]
    rw [e]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (sub_mem ?_ ?_))
    · exact add_comm n 1 ▸ Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G)
        1 n ▸ Ideal.mul_mem_mul hw hc
    · exact Ideal.IsTwoSided.pow_add (I := MonoidAlgebra.augmentationIdeal R G) n 1 ▸
        Ideal.mul_mem_mul hc hw
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  show (g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h) ∈ dimensionSubgroup R G (p + q + 1)
  rw [show (g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h) = (g * h * g⁻¹ * h⁻¹)⁻¹ *
    ((g⁻¹ * h⁻¹) * (g * h * g⁻¹ * h⁻¹) * (g⁻¹ * h⁻¹)⁻¹) by group]
  exact key _ (commutator_mem_dimensionSubgroup hg hh)

/-- The bracket `DimensionQuotient.bracket R G p q` sends the classes of `g ∈ D_p(G, R)` and
`h ∈ D_q(G, R)` to the class of the footnote's commutator `ghg⁻¹h⁻¹` in `D_{p+q}/D_{p+q+1}`.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionQuotient.bracket_mk_mk (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    DimensionQuotient.bracket R G p q (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩))
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩)) =
      Additive.ofMul (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, commutator_mem_dimensionSubgroup hg hh⟩ :
        DimensionQuotient R G (p + q : ℕ+)) :=
  rfl

/-- The bracket `DimensionQuotient.bracket R G p q` sends the classes of `g ∈ D_p(G, R)` and
`h ∈ D_q(G, R)` to the class of the printed commutator `g⁻¹h⁻¹gh` in `D_{p+q}/D_{p+q+1}`: the
bracket induced by the footnote's commutator `ghg⁻¹h⁻¹` is the one induced by the displayed one.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionQuotient.mk_commutator_eq_mk_inv_commutator_d9 (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    DimensionQuotient.bracket R G p q (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩))
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩)) =
      Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h,
        inv_commutator_mem_dimensionSubgroup hg hh⟩ : DimensionQuotient R G (p + q : ℕ+)) :=
  (DimensionQuotient.bracket_mk_mk p q hg hh).trans
    (congrArg Additive.ofMul (DimensionQuotient.mk_commutator_eq_mk_printed_commutator hg hh))

/-- `DimensionQuotient.bracket R G p q` is the `(p, q)` component of the bracket
`DimensionGraded.bracket R G` on `D(G, R)`: on the pieces of degrees `p` and `q` it is that bracket
followed by the inclusion of the piece of degree `p + q`.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionGraded.bracket_of_of (p q : ℕ+) (x : Additive (DimensionQuotient R G p))
    (y : Additive (DimensionQuotient R G q)) :
    DimensionGraded.bracket R G
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) p x)
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) q y) =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q)
        (DimensionQuotient.bracket R G p q x y) := by
  simp only [DimensionGraded.bracket, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.compHom_apply_apply]

/-- The source's case `R = ℤ`: in `D(G) = DimensionGraded ℤ G`, the bracket `⁅·, ·⁆` of the classes
of `g ∈ D_p(G)` and `h ∈ D_q(G)` is the class of the printed commutator `g⁻¹h⁻¹gh` in degree
`p + q`.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem DimensionGraded.bracket_of_mk_of_mk_int (p q : ℕ+) {G : Type*} [Group G] {g h : G}
    (hg : g ∈ dimensionSubgroup ℤ G p) (hh : h ∈ dimensionSubgroup ℤ G q) :
    ⁅(DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) p
        (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩)) : DimensionGraded ℤ G),
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) q
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩))⁆ =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) (p + q)
        (Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h,
          inv_commutator_mem_dimensionSubgroup hg hh⟩)) :=
  (DimensionGraded.bracket_of_of p q _ _).trans
    (congrArg _ (DimensionQuotient.mk_commutator_eq_mk_inv_commutator_d9 p q hg hh))

end

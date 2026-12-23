import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.SpectralObject

/-!
# The pages of the spectral sequence of a tower as images

The object at `(p, q)` of page `r` is the image of a map between the homotopy groups of two homotopy
fibres of the tower. For a tower `⋯ → X(1) → X(0) → X(-1) → ⋯` without homotopy in negative index,
the column `0` of page `r` vanishes where `X(r - 1) ⟶ X(0)` induces zero on homotopy.
-/

universe w v u

open CategoryTheory Opposite OrderDual

namespace ComplementaryLemmas.Tower

/-- The arrow `n ⟶ m`, `m ≤ n`, of the integers in decreasing order. -/
abbrev gap (n m : ℤ) (h : m ≤ n := by omega) : toDual n ⟶ toDual m :=
  homOfLE (toDual_le_toDual.2 h)

section

variable (E : Abelian.SpectralObject AddCommGrpCat.{w} ℤᵒᵈ) (r p q n : ℤ) (hr : 1 ≤ r)
  (hn : n = p + q)

/-- For a spectral object indexed by the integers in decreasing order, the surjection of
`H^{p+q}(p + r - 1 ≥ p - 1)` onto the object at `(p, q)` of page `r`. -/
noncomputable def objectProj :
    (E.H n).obj (ComposableArrows.mk₁ (gap (p + r - 1) (p - 1))) ⟶
      ((E.spectralSequence towerCore).page r).X (p, q) :=
  E.toCycles (gap (p + r - 1) p) (gap p (p - 1)) (gap (p + r - 1) (p - 1)) rfl n ≫
    E.πE (gap (p + r - 1) p) (gap p (p - 1)) (gap (p - 1) (p - r)) (n - 1) n (n + 1) ≫
    (E.spectralSequencePageXIso towerCore r hr (p, q) (toDual (p + r - 1)) (toDual p)
      (toDual (p - 1)) (toDual (p - r)) rfl rfl rfl rfl (n - 1) n (n + 1) hn).inv

/-- The inclusion of the object at `(p, q)` of page `r` into `H^{p+q}(p ≥ p - r)`. -/
noncomputable def objectIncl :
    ((E.spectralSequence towerCore).page r).X (p, q) ⟶
      (E.H n).obj (ComposableArrows.mk₁ (gap p (p - r))) :=
  (E.spectralSequencePageXIso towerCore r hr (p, q) (toDual (p + r - 1)) (toDual p)
      (toDual (p - 1)) (toDual (p - r)) rfl rfl rfl rfl (n - 1) n (n + 1) hn).hom ≫
    E.ιE (gap (p + r - 1) p) (gap p (p - 1)) (gap (p - 1) (p - r)) (n - 1) n (n + 1) ≫
    E.fromOpcycles (gap p (p - 1)) (gap (p - 1) (p - r)) (gap p (p - r)) rfl n

/-- The projection onto a page is an epimorphism. -/
instance : Epi (objectProj E r p q n hr hn) := by
  unfold objectProj
  infer_instance

/-- The inclusion of a page is a monomorphism. -/
instance : Mono (objectIncl E r p q n hr hn) := by
  unfold objectIncl
  infer_instance

/-- Sequences of one arrow of an ordered set have at most one morphism between them. -/
theorem mk₁_hom_ext {D D' : ComposableArrows ℤᵒᵈ 1} (φ ψ : D ⟶ D') : φ = ψ := by
  ext <;> exact Subsingleton.elim _ _

/-- The objects of page `r` are the images of
`H^{p+q}(p + r - 1 ≥ p - 1) ⟶ H^{p+q}(p ≥ p - r)`. -/
theorem objectProj_comp_objectIncl
    (φ : ComposableArrows.mk₁ (gap (p + r - 1) (p - 1)) ⟶ ComposableArrows.mk₁ (gap p (p - r))) :
    objectProj E r p q n hr hn ≫ objectIncl E r p q n hr hn = (E.H n).map φ := by
  simp only [objectProj, objectIncl, Category.assoc, Iso.inv_hom_id_assoc,
    Abelian.SpectralObject.πE_ιE_assoc, Abelian.SpectralObject.p_fromOpcycles,
    Abelian.SpectralObject.toCycles_i_assoc, ← Functor.map_comp]
  exact congrArg (E.H n).map (mk₁_hom_ext _ _)

include hn in
/-- The object at `(p, q)` of page `r` vanishes if and only if the map
`H^{p+q}(p + r - 1 ≥ p - 1) ⟶ H^{p+q}(p ≥ p - r)` is zero. -/
theorem isZero_page_iff_map
    (φ : ComposableArrows.mk₁ (gap (p + r - 1) (p - 1)) ⟶ ComposableArrows.mk₁ (gap p (p - r))) :
    Limits.IsZero (((E.spectralSequence towerCore).page r).X (p, q)) ↔ (E.H n).map φ = 0 := by
  rw [← objectProj_comp_objectIncl E r p q n hr hn φ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h.eq_of_tgt (objectProj E r p q n hr hn) 0, Limits.zero_comp]
  · exact .of_epi_eq_zero (objectProj E r p q n hr hn) (Limits.zero_of_comp_mono _ h)

end

variable {C : Type u} [Category.{v} C] (S : FiberTheory.{w} C) (X : ℤᵒᵖ ⥤ C)

/-- For a map of arrows whose targets have no homotopy, the map of homotopy fibres induces zero on
homotopy if and only if the map of sources does. -/
theorem group_fiber_map_eq_zero_iff {a b : Arrow C} (φ : a ⟶ b) (k : ℤ)
    (ha : ∀ x : (S.group k).obj a.right, x = 0)
    (hb : ∀ x : (S.group (1 + k)).obj b.right, x = 0) :
    (S.group k).map (S.fiber.map φ) = 0 ↔ (S.group k).map φ.left = 0 := by
  constructor
  · intro h
    ext x
    obtain ⟨z, rfl⟩ := (S.exact_proj k a x).1 (ha _)
    refine (proj_apply S k φ z).symm.trans ?_
    rw [h]
    exact map_zero ((S.group k).map (S.proj.app b)).hom
  · intro h
    ext z
    have e : (S.group k).map (S.proj.app b) ((S.group k).map (S.fiber.map φ) z) = 0 := by
      rw [proj_apply, h]
      rfl
    obtain ⟨y, hy⟩ := (S.exact_boundary_proj (1 + k) k rfl b _).1 e
    rw [← hy, hb y]
    exact map_zero ((S.boundary (1 + k) k rfl).app b).hom

/-- In a tower without homotopy in negative index, the object at `(0, q)` of page `r = m + 1`
vanishes if and only if the map `X(m) ⟶ X(0)` induces zero on homotopy groups of degree `-q`. -/
theorem isZero_page_iff (hX : ∀ n < 0, ∀ (k : ℤ) (x : (S.group k).obj (X.obj (op n))), x = 0)
    (r m q : ℤ) (hr : 1 ≤ r) (hm : m + 1 = r) :
    Limits.IsZero (((towerSpectralSequence S X).page r).X (0, q)) ↔
      (S.group (-q)).map (towerMap X m 0 (by omega)) = 0 := by
  obtain rfl : m = 0 + r - 1 := by omega
  let φ : ComposableArrows.mk₁ (gap (0 + r - 1) (0 - 1)) ⟶ ComposableArrows.mk₁ (gap 0 (0 - r)) :=
    ComposableArrows.homMk₁ (gap (0 + r - 1) 0) (gap (0 - 1) (0 - r)) (Subsingleton.elim _ _)
  exact (isZero_page_iff_map (towerSpectralObject S X) r 0 q q hr (zero_add q).symm φ).trans
    (group_fiber_map_eq_zero_iff S
      (((orderDualEquivalence ℤ).functor ⋙ X).mapArrow.map ((toArrow _).map φ)) (-q)
      (hX (0 - 1) (by omega) _) (hX (0 - r) (by omega) _))

end ComplementaryLemmas.Tower

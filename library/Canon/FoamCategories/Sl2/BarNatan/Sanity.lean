/-
Tests for Bar-Natan's relations on foams between ladders.
-/
import Canon.FoamCategories.Sl2.BarNatan
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.BarNatanCircles
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.BarNatanFoamZero
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.BarNatanSurfaces
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FoamWeight

/-!
# Tests for Bar-Natan's relations

* Among foams the dotted surfaces labelled `1` obey the relations of Bar-Natan's category and no
  others: a torus is `2`, a handle is twice a dot, and a sheet and the dotted sheet are independent.
* The surfaces add no relations between foams of ladders but the vanishing of the parameter.
* By the relations closed surfaces have their values and a handle is twice a dot. Theta foams are
  `1`, `-1` and `0`, necks of the circles of ladders are cut, and two dots on a facet vanish.
* Foams with vanishing parameter satisfy the relations. Foams with a free parameter do not, nor do
  formal combinations of diagrams.
* Foams with further relations satisfy them exactly when the parameter vanishes.
-/

namespace FoamCat.Sl2.BarNatanSanity

open BarNatan PresentedBicategory FurtherTheory.BarNatan FurtherTheory.FreeFoam

noncomputable section

variable {m : ℕ}

/-! ## Dotted surfaces labelled `1` -/

section Surfaces

/-- The places of the surfaces are the regions, where the elementary foam is the parameter, and the
uprights and rungs labelled `1`, where it is a dot. -/
theorem dom_eq_cod_iff (g : Gen m) : g.dom = g.cod ↔
    g.1.2 = ⟨_, _, .param⟩ ∨ (∃ j, g.1.2 = ⟨_, _, .dot j⟩) ∨ ∃ a, g.1.2 = ⟨_, _, .rungDot a⟩ := by
  obtain ⟨⟨ℓ, s, t, g⟩, hg⟩ := g
  cases g
  case exchange a b =>
    have : ¬a = b := fun h => hg.2.2 (congrArg Prod.snd h)
    simp [Gen.dom, Gen.cod, this]
  all_goals simp [Gen.dom, Gen.cod]

variable (p : Place m) (C : p.Surface)

/-- A closed component of genus `g` with `d` dots is `2 ^ g` if `g + d = 1` and `0` otherwise: a
sphere is `0`, a sphere with one dot `1`, and a torus `2`. -/
theorem closed_component (g d : ℕ) :
    p.foam (C.addClosed g d) - (if g + d = 1 then 2 ^ g else 0 : ℕ) • p.foam C ∈
      surfaceIdeal p.1.reg p.1.dom p.1.cod :=
  (Submodule.Quotient.eq _).1 ((dottedFunction_foam p).addClosed C g d)

/-- A handle is twice a dot (p. 48). -/
theorem handle (x : Port p.curve p.curve) :
    p.foam (C.addHandle x) - 2 • p.foam (C.addDots x 1) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod :=
  (Submodule.Quotient.eq _).1 ((dottedFunction_foam p).addHandle C x)

/-- The surfaces in a region and over an upright obey the relations of Bar-Natan's category of
dotted cobordisms and no others. -/
theorem combination_mem_iff (hp : p.1.dom = []) (c : p.Surface →₀ ℤ) :
    (c.sum fun C n => n • p.foam C) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod ↔
      (c.sum fun C n => n • Cob3Dotl.homMk ℤ C) = 0 :=
  sum_foam_mem_iff p c hp

/-- Every surface is a combination of the identity foam and the elementary foam at its place. -/
theorem exists_ladderFoam : ∃ a b : ℤ,
    p.foam C - ladderFoam (a • 1 + b • FreeAlgebra.ι ℤ ([], p.1, [])) ∈
      surfaceIdeal p.1.reg p.1.dom p.1.cod :=
  ⟨_, _, foam_sub_value_mem p C⟩

/-- A sheet labelled `1` with a handle is twice the elementary dot (p. 48). -/
theorem handle_sheet (y : Port p.curve p.curve) :
    p.foam ((DottedCobordism.id p.curve).addHandle y) -
      2 • ladderFoam (FreeAlgebra.ι ℤ ([], p.1, [])) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod :=
  foam_addHandle_id_sub_mem p y

/-- The surfaces add no relations between foams of ladders but that the parameter vanishes. -/
theorem ladderFoam_mem_iff {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m} :
    ladderFoam ρ ∈ surfaceIdeal x u v ↔ ρ ∈ zeroIdeal x u v :=
  ladderFoam_mem_surfaceIdeal_iff

/-- A sheet labelled `1` and the same sheet with a dot are independent among foams with dotted
surfaces. -/
theorem sheet_independent {ℓ : Labels m} {j : Fin m} (hj : ℓ j = 1) {a b : ℤ}
    (h : ladderFoam (a • 1 + b • foamCell (some ℓ) [] (.dot j) []) ∈ surfaceIdeal (some ℓ) [] []) :
    a = 0 ∧ b = 0 :=
  eq_zero_of_dot_mem_zeroIdeal hj (ladderFoam_mem_iff.1 h)

end Surfaces

/-! ## Foams between ladders -/

section Ladders

variable {E : ∀ (x : Option (Labels m)) (u v : List (Rung m)),
    foamCells x u v → foamCells x u v → Prop} (h : SatisfiesBarNatan E)
  {x : Option (Labels m)} {u v : List (Rung m)} {ρ σ : foamCells x u v} {ℓ : Labels m} {a : Step m}

include h

/-- By the relations, foams that agree with vanishing parameter are equal. -/
theorem equal_of_sub_mem (e : ρ.1 - σ.1 ∈ zeroIdeal x u v) : E x u v ρ σ :=
  satisfiesBarNatan_iff.1 h _ _ _ _ _ e

/-- By the relations, what vanishes with the parameter is `0`. -/
theorem equal_zero_of_mem (e : ρ.1 ∈ zeroIdeal x u v) : E x u v ρ 0 :=
  equal_of_sub_mem h ((sub_zero ρ.1).symm ▸ e)

/-- The relations of foams between ladders hold, so also those of facets labelled `2`. -/
theorem equal_of_sub_mem_foamIdeal (e : ρ.1 - σ.1 ∈ foamIdeal x u v) : E x u v ρ σ :=
  equal_of_sub_mem h (foamIdeal_le_zeroIdeal e)

/-- A foam that is the dotted surface `C` with one more closed component, of genus `g` with `d`
dots, is `2 ^ g` times the foam `C` if `g + d = 1` and `0` otherwise: a sphere labelled `1` is `0`,
with a dot it is `1`, and a torus is `2`. -/
theorem closed_component_equal {p : Place m} {C : p.Surface} {g d : ℕ}
    {ρ σ : foamCells p.1.reg p.1.dom p.1.cod}
    (hρ : ladderFoam ρ.1 - p.foam (C.addClosed g d) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod)
    (hσ : ladderFoam σ.1 - p.foam C ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod) :
    E p.1.reg p.1.dom p.1.cod ρ ((if g + d = 1 then 2 ^ g else 0 : ℕ) • σ) := by
  refine h _ _ _ _ _ ?_
  convert add_mem (add_mem hρ (closed_component p C g d))
    (neg_mem (nsmul_mem hσ (if g + d = 1 then 2 ^ g else 0))) using 1
  simp only [map_sub, AddSubmonoidClass.coe_nsmul, map_nsmul, smul_sub]
  abel

/-- A foam that is the dotted surface `C` with a handle is twice the foam `C` with a dot in place of
the handle (p. 48). -/
theorem handle_equal {p : Place m} {C : p.Surface} {y : Port p.curve p.curve}
    {ρ σ : foamCells p.1.reg p.1.dom p.1.cod}
    (hρ : ladderFoam ρ.1 - p.foam (C.addHandle y) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod)
    (hσ : ladderFoam σ.1 - p.foam (C.addDots y 1) ∈ surfaceIdeal p.1.reg p.1.dom p.1.cod) :
    E p.1.reg p.1.dom p.1.cod ρ (2 • σ) := by
  refine h _ _ _ _ _ ?_
  convert add_mem (add_mem hρ (handle p C y)) (neg_mem (nsmul_mem hσ 2)) using 1
  simp only [map_sub, AddSubmonoidClass.coe_nsmul, map_nsmul, smul_sub]
  abel

/-- Two dots on an upright are `0`, between any rungs. -/
theorem two_dots (j : Fin m) (hc) :
    E x (u ++ v) (u ++ v) ⟨foamCell x u (.dot j) v * foamCell x u (.dot j) v, hc⟩ 0 :=
  equal_zero_of_mem h (dot_sq_mem_zeroIdeal x u v j)

/-- Two dots on a rung are `0`. -/
theorem two_dots_rung (a : Step m) (hc) :
    E x [.single a] [.single a] ⟨foamCell x [] (.rungDot a) [] * foamCell x [] (.rungDot a) [], hc⟩
      0 :=
  equal_zero_of_mem h (rungDot_sq_mem_zeroIdeal a x)

/-- **Theta foams** (p. 51): a sphere labelled `1` with a facet labelled `2` attached along its
equator, here the one swept by a digon, is `1` with a dot on its right half, `-1` with a dot on its
left half, and `0` with no dots or with several. -/
theorem theta (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) (α β : ℕ) (hc) :
    E (some ℓ) [] [] ⟨foamCell (some ℓ) [] (.create a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ^ α *
          foamCell (some ℓ) [.single a] (.dot a.left) [.single a.reverse] ^ β) *
        foamCell (some ℓ) [] (.annihilate a) [], hc⟩
      ⟨(if α + β = 1 then (-1) ^ β else 0 : ℤ) • 1, Submodule.smul_mem _ _ (one_mem_cells _ _)⟩ :=
  equal_of_sub_mem h (digon_sphere_mem hs ht α β)

/-- Theta foams in a rung labelled `2`, which opens into two rungs and is closed by minus `merge`,
have the same values. -/
theorem theta_rung (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) (α β : ℕ) (hc) :
    E (some ℓ) [.double a] [.double a] ⟨foamCell (some ℓ) [] (.split a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.right) [.single a] ^ α *
          foamCell (some ℓ) [.single a] (.dot a.left) [.single a] ^ β) *
        -foamCell (some ℓ) [] (.merge a) [], hc⟩
      ⟨(if α + β = 1 then (-1) ^ β else 0 : ℤ) • 1, Submodule.smul_mem _ _ (one_mem_cells _ _)⟩ :=
  equal_of_sub_mem h (rung_sphere_mem hs ht α β)

/-- The neck that the circle of a digon sweeps is cut with dots on its right half. -/
theorem neck (hs : ℓ a.source = 0) (ht : ℓ a.target = 2)
    {ρ : foamCells (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]}
    (hρ : ρ.1 = foamCell (some ℓ) [] (.annihilate a) [] * foamCell (some ℓ) [] (.create a) [] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] +
        foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
          foamCell (some ℓ) [] (.annihilate a) [] * foamCell (some ℓ) [] (.create a) []) :
    E (some ℓ) _ _ ρ ⟨1, one_mem_cells _ _⟩ :=
  equal_of_sub_mem_foamIdeal h (hρ ▸ neck_right hs ht)

/-- A dot that moves across the seam of a facet labelled `2` changes its sign. -/
theorem dot_slide (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) (hc hc') :
    E (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]
      ⟨foamCell (some ℓ) [.single a] (.dot a.left) [.single a.reverse], hc⟩
      ⟨-foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse], hc'⟩ :=
  equal_of_sub_mem_foamIdeal h (by
    rw [sub_neg_eq_add]
    exact leftDot_add_rightDot hs ht)

end Ladders

/-! ## Equalities with and without the relations -/

/-- Example: foams with vanishing parameter satisfy Bar-Natan's relations. -/
theorem satisfiesBarNatan_equal : SatisfiesBarNatan (FoamZero.Equal (m := m)) :=
  satisfiesBarNatan_foamZero

/-- **All relations of foams are asked**: an equality satisfies them exactly if it identifies the
foams that agree with vanishing parameter, so also by the relations of facets labelled `2`. -/
theorem satisfiesBarNatan_iff_equal {E : ∀ (x : Option (Labels m)) (u v : List (Rung m)),
      foamCells x u v → foamCells x u v → Prop} :
    SatisfiesBarNatan E ↔ ∀ x u v ρ σ, FoamZero.Equal x u v ρ σ → E x u v ρ σ :=
  satisfiesBarNatan_iff

/-- With vanishing parameter the empty foam has no torsion, so there the relations do not hold by a
collapse. -/
theorem smul_one_ne_zero (ℓ : Labels m) {n : ℤ} (hn : n ≠ 0) :
    ¬ FoamZero.Equal (some ℓ) [] [] ⟨n • 1, Submodule.smul_mem _ n (one_mem_cells _ _)⟩ 0 := by
  intro h
  have h' : n • (1 : Cell m) - 0 ∈ zeroIdeal (some ℓ) [] [] := h
  rw [sub_zero] at h'
  exact hn (eq_zero_of_smul_one_mem_zeroIdeal h')

/-- **What the relations say of foams**: when foams are subject to their relations and others, `R`,
Bar-Natan's relations hold exactly if the parameter vanishes. -/
theorem satisfiesBarNatan_ideal_iff
    {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m)}
    (hR : ∀ x u v, relations x u v ⊆ R x u v) :
    (SatisfiesBarNatan fun x u v ρ σ =>
        ρ.1 - σ.1 ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R x u v) ↔
      ∀ ℓ, foamCell (some ℓ) [] .param [] ∈
        ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R (some ℓ) [] [] := by
  refine ⟨fun h ℓ => ?_, fun h => satisfiesBarNatan_iff.2 fun x u v ρ σ e => ?_⟩
  · have h' := equal_zero_of_mem (x := some ℓ) (u := []) (v := [])
      (ρ := ⟨foamCell (some ℓ) [] .param [], foamCell_mem_of_eq rfl rfl⟩) h param_mem_zeroIdeal
    rwa [ZeroMemClass.coe_zero, sub_zero] at h'
  · rw [← subst_ι_self (ρ.1 - σ.1)]
    refine subst_mem_ideal ι_mem_foamCells (fun x u v ρ hρ hc => ?_) e
    rw [subst_ι_self]
    rcases hρ with hρ | ⟨rfl, rfl, rfl⟩
    · exact mem_ideal_of_mem (hR _ _ _ hρ) hc
    · rcases x with _ | ℓ
      · simp [foamCell]
      · exact h ℓ

/-- Non-example: with a free parameter the relations fail, since two dots are the parameter. -/
theorem not_satisfiesBarNatan_free_parameter :
    ¬ SatisfiesBarNatan (m := m) fun x u v ρ σ => ρ.1 - σ.1 ∈ foamIdeal x u v := by
  obtain ⟨ℓ⟩ : Nonempty (Labels m) := inferInstance
  exact fun h => param_notMem_foamIdeal
    ((satisfiesBarNatan_ideal_iff fun _ _ _ => subset_rfl).1 h ℓ)

/-- Non-example: the relations hold inside all foams, so also between two different ladders. They
fail for an equality that is equality of formal combinations of diagrams there. -/
theorem not_satisfiesBarNatan_between :
    ¬ SatisfiesBarNatan (m := 2) fun _ u v ρ σ => u = v ∨ ρ = σ := by
  intro h
  let a : Step 2 := (1, 0)
  have hc : foamCell (some ![1, 1]) [] (.dot 0) [] * foamCell (some ![1, 1]) [] (.dot 0) [] *
      foamCell (some ![1, 1]) [] (.create a) [] ∈
      foamCells (some ![1, 1]) [] [.single a, .single a.reverse] :=
    mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (foamCell_mem_of_eq rfl rfl)
  rcases equal_zero_of_mem (ρ := ⟨_, hc⟩) h (mul_mem_ideal_of_mem_cells
    (dot_sq_mem_zeroIdeal (some ![1, 1]) [] [] 0) (foamCell_mem_of_eq rfl rfl)) with h | h
  · exact List.cons_ne_nil _ _ h.symm
  · have h' := congrArg (count [⟨_, _, .dot 0⟩, ⟨_, _, .create a⟩]) (congrArg Subtype.val h)
    simp only [map_mul, ZeroMemClass.coe_zero, map_zero] at h'
    rw [count_foamCell rfl (by decide) (by simp), count_foamCell rfl (by decide) (by simp)] at h'
    exact one_ne_zero h'

/-- Non-example: equality of formal combinations of diagrams does not satisfy the relations. -/
theorem not_satisfiesBarNatan_eq : ¬ SatisfiesBarNatan (m := 2) fun _ _ _ ρ σ => ρ = σ :=
  fun h => not_satisfiesBarNatan_between fun x u v ρ σ e => Or.inr (h x u v ρ σ e)

end

end FoamCat.Sl2.BarNatanSanity

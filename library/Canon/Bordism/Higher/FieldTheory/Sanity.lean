/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Unoriented.Monoidal
import Canon.HigherCat.HoMonoidal.Sanity
import Canon.Lemmas.HigherBord.InducedStructure
import Canon.Lemmas.HigherCat.LineBraided

/-!
# Tests of the symmetric monoidal structure that a field theory induces

* Existence and uniqueness: a map of symmetric monoidal Segal spaces induces exactly one structure
  on every composite (`existsUnique_isInducedStructure`), so a looped field theory does on the
  functor from an ordinary bordism category (`existsUnique_isInducedStructure_theory`).
* Values: the comparisons of the composite are those of the two functors, one after the other
  (`IsInducedStructure.exists_comparisons`).
* Given back: on the functor of the map itself the structure is the one that carries the tensor
  products and the unit of the source to those of the target (`isInducedStructure_id_iff`).
* Failure: on the even and odd lines the identity induces exactly one structure on the identity
  functor (`existsUnique_isInducedStructure_lines`), the one whose comparisons have the sign `0`,
  and not the one whose comparisons have the sign `1` (`isInducedStructure_lines_iff`,
  `exists_isInducedStructure_lines_and_not`).
-/

namespace HigherBord

universe u v w

open CategoryTheory HigherCat Simplicial Opposite

section Map

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
  {cA : InducedComparisons A} {cB : InducedComparisons B} {f : A ⟶ B}

/-- Nothing is added by the identity functor. -/
theorem instComp_id (s : (hoCat.map (f.app (1 : ℕ))).Braided) :
    Functor.Braided.instComp (𝟭 _) (hoCat.map (f.app (1 : ℕ))) = s := by
  refine Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
    (Functor.LaxMonoidal.ext ?_ (funext fun X => funext fun Y => ?_)))
  · exact (congrArg (s.ε ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  · exact (congrArg (s.μ X Y ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- **Given back.** On the functor of the map itself the structure that the map induces is the one
that carries the tensor products and the unit of the source to those of the target. -/
theorem isInducedStructure_id_iff (s : (hoCat.map (f.app (1 : ℕ))).Braided) :
    IsInducedStructure cA cB f (𝟭 _) s ↔ FurtherTheory.IsInducedMonoidal cA cB f := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [instComp_id b]
  · exact fun h => ⟨s, h, (instComp_id s).symm⟩

/-- **The comparisons** of the composite are those of the two functors, one after the other. -/
theorem IsInducedStructure.exists_comparisons {C : Type v} [Category.{w} C] [MonoidalCategory C]
    [BraidedCategory C] {F : C ⥤ hoCat (A.obj (1 : ℕ))} [F.Braided]
    {s : (F ⋙ hoCat.map (f.app (1 : ℕ))).Braided} (h : IsInducedStructure cA cB f F s) :
    ∃ b : (hoCat.map (f.app (1 : ℕ))).Braided, FurtherTheory.IsInducedMonoidal cA cB f ∧
      s.ε = b.ε ≫ (hoCat.map (f.app (1 : ℕ))).map (Functor.LaxMonoidal.ε F) ∧
      ∀ X Y, s.μ X Y = b.μ _ _ ≫ (hoCat.map (f.app (1 : ℕ))).map (Functor.LaxMonoidal.μ F X Y) := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, rfl, fun _ _ => rfl⟩

end Map

/-- **Field theories.** A fully extended field theory `Z` with values in a symmetric monoidal
`(∞, n)`-category, looped `k` times, induces exactly one structure on every symmetric monoidal
functor from the closed manifolds and bordisms. -/
theorem existsUnique_isInducedStructure_theory {k : ℕ} (B : BordGamma (1 + k) (1 + k))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)} (Z : B.obj ⟶ C)
    (b : (B.obj.obj (0 : ℕ)).Obj) (c : (C.obj (0 : ℕ)).Obj)
    (hc : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = c)
    [MonoidalCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))]
    [MonoidalCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((loopGamma k C c).obj (1 : ℕ)))]
    (cB : InducedComparisons (loopGamma k B.obj b)) (cC : InducedComparisons (loopGamma k C c))
    (F : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma k B.obj b).obj (1 : ℕ)))
    [F.Braided] :
    ∃! s : (F ⋙ hoCat.map ((loopGammaMap k Z hc).app (1 : ℕ))).Braided,
      IsInducedStructure cB cC (loopGammaMap k Z hc) F s :=
  existsUnique_isInducedStructure cB cC _ F

section Lines

attribute [local instance] lineMonoidal lineSymmetric

/-- **On the lines** the identity induces exactly one structure on the identity functor. -/
theorem existsUnique_isInducedStructure_lines : ∃ C : InducedComparisons lineGamma,
    ∃! s : (𝟭 (hoCat (lineGamma.obj (1 : ℕ))) ⋙
        hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))).Braided,
      IsInducedStructure C C (𝟙 lineGamma) (𝟭 _) s :=
  inducedComparisons_lineSymmetric.elim fun C => ⟨C, existsUnique_isInducedStructure C C _ _⟩

/-- The identities by which the functors of the identity commute with those of `Γ` have sign `0`. -/
theorem lineSgn_hoNatIso {m : SegalGamma} (g : m ⟶ (1 : ℕ)) (T : hoCat (lineGamma.obj m)) :
    lineSgn 0 ((FurtherTheory.hoNatIso (𝟙 lineGamma) g).hom.app T) = 0 ∧
      lineSgn 0 ((FurtherTheory.hoNatIso (𝟙 lineGamma) g).inv.app T) = 0 := by
  constructor
  · rw [FurtherTheory.hoNatIso, eqToIso.hom, eqToHom_app, lineSgn_eqToHom]
  · rw [FurtherTheory.hoNatIso, eqToIso.inv, eqToHom_app, lineSgn_eqToHom]

/-- **On the lines** a structure whose tensor comparisons all have the sign `t` is induced by the
identity if and only if `t = 0`. -/
theorem isInducedStructure_lines_iff (C : InducedComparisons lineGamma) {t : ZMod 2}
    (s : (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))).Braided)
    (hs : ∀ X Y, lineSgn 0 (s.μ X Y) = t) :
    IsInducedStructure C C (𝟙 lineGamma) (𝟭 _) s ↔ t = 0 := by
  have hmap {p q : hoCat (lineGamma.obj (1 : ℕ))} (g : p ⟶ q) := lineSgn_map_of_eq
    (G := hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))) (hoCat.map_id _) g
  have hobj {m : SegalGamma} {F G : hoCat (lineGamma.obj m) ⥤ hoCat (lineGamma.obj (1 : ℕ))}
      (α : F ≅ G) (T : hoCat (lineGamma.obj m)) : lineSgn 0 (α.hom.app
        ((hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app m)).obj T)) =
          lineSgn 0 (α.hom.app T) := by
    rw [show (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app m)).obj T = T from
      Functor.congr_obj (hoCat.map_id _) T]
  rw [isInducedStructure_id_iff]
  constructor
  · intro h
    have key := congrArg (lineSgn 0) (h.1 (lineObj 0))
    rw [lineSgn_comp, lineSgn_comp, lineSgn_comp, hs, hmap, lineSgn_tensorHom, hobj,
      (lineSgn_hoNatIso _ _).1, (lineSgn_hoNatIso _ _).1, (lineSgn_hoNatIso _ _).2] at key
    simpa using key
  · rintro rfl
    refine ⟨fun T => lineHom_ext ?_, fun T => lineHom_ext ?_⟩
    · rw [lineSgn_comp, lineSgn_comp, lineSgn_comp, hs, hmap, lineSgn_tensorHom, hobj,
        (lineSgn_hoNatIso _ _).1, (lineSgn_hoNatIso _ _).1, (lineSgn_hoNatIso _ _).2]
      simp
    · have hε : lineSgn 0 s.ε = 0 := by
        have h := congrArg (lineSgn 0) (Functor.LaxMonoidal.left_unitality
          (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))) (lineObj 0))
        rw [lineSgn_comp, lineSgn_comp, hs, hmap, lineSgn_whiskerRight, lineSgn_leftUnitor_hom,
          lineSgn_leftUnitor_hom] at h
        simpa using h.symm
      rw [lineSgn_comp, lineSgn_comp, hε, hmap, hobj, (lineSgn_hoNatIso _ _).2]
      simp

/-- **Not every structure is induced** by the identity of the lines. -/
theorem exists_isInducedStructure_lines_and_not : ∃ (C : InducedComparisons lineGamma)
    (s s' : (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))).Braided),
    IsInducedStructure C C (𝟙 lineGamma) (𝟭 _) s ∧
      ¬ IsInducedStructure C C (𝟙 lineGamma) (𝟭 _) s' := by
  obtain ⟨C⟩ := inducedComparisons_lineSymmetric
  obtain ⟨s, -, hs⟩ := exists_braided_lineSgn _ (hoCat.map_id (lineGamma.obj (1 : ℕ))) 0
  obtain ⟨s', -, hs'⟩ := exists_braided_lineSgn _ (hoCat.map_id (lineGamma.obj (1 : ℕ))) 1
  exact ⟨C, s, s', (isInducedStructure_lines_iff C s hs).2 rfl,
    fun h => one_ne_zero ((isInducedStructure_lines_iff C s' hs').1 h)⟩

end Lines

end HigherBord

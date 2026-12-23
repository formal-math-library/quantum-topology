/-
The surgery map of homology cylinders from the rows of the calculus of forms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.Tangle
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormCalculus
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormFiltration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.FrameClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Trivial
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.GraphRule
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafMaps
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.Spans
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Value.FrameForm
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepSlotCap
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ValueLaws
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StrutValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking

/-!
# The surgery map from the rows of the calculus of forms

Forms of deep braids exist and are unique, so their classes are linear maps of Drinfeld–Kohno
elements when forms multiply with their braids.  With single surgeries read as forms, leaves
carried by maps of braids and values of cuts independent of the cut, these maps give the rule on
graphs and so the surgery map.

## Main results

* `CylinderLie.exists_formMaps`: the linear maps of the forms.
* `CylinderLie.exists_surgeryMap_of_rows`: the surgery map.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram StrandChord ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open ChordRoot CutTree Braid

variable {g m : ℕ} {T : CongruenceFiltration (Cylinder g)}

/-- **The linear maps of the forms**, where the product of two forms is the form side by side and
this is the form of the product of braids, modulo the next degree. -/
theorem exists_formMaps (hT : IsYFiltration T) (k : ℕ+)
    (hframe : ∀ (i j : ℕ+) {m n : ℕ} {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
      {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {u v : Cylinder g},
      c ∈ pureLCS m i → d ∈ pureLCS n j → IsFrameForm col c u → IsFrameForm col' d v →
      ∃ w : Cylinder g, IsFrameForm (besideSites col col') (besideBraid c d) w ∧
        YEquivalent ((i : ℕ) + j) (u * v) w)
    (hsplit : ∀ (k : ℕ+) {m : ℕ} {col : Fin m → LeafSite g m}
      {c d : ↥(PureBraidGroup m)} {u w : Cylinder g},
      c ∈ pureLCS m k → d ∈ pureLCS m k → IsFrameForm col ↑(c * d) u →
      IsFrameForm (besideSites col col) (besideBraid c d) w → YEquivalent ((k : ℕ) + 1) u w) :
    ∃ φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ]
        RationalAssociatedGraded T,
      ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
        ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
          φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu := by
  have hrel : ∀ {l : ℕ} {x y : Cylinder g}, 1 ≤ l → YEquivalent l x y → T.rel l x y :=
    fun {l x y} hl h => (hT.2 ⟨l, hl⟩ x y).2 h
  have key : ∀ {n : ℕ} (col : Fin n → LeafSite g n), ∃ φ : DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ]
      RationalAssociatedGraded T, IsFramePlaces col → ∀ c ∈ pureLCS n k, ∀ (u : Cylinder g)
        (hu : T.rel k u 1), IsFrameForm col ↑c u →
          φ (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu := by
    intro n col
    by_cases hcol : IsFramePlaces col
    · obtain ⟨φ, hφ⟩ := exists_formMap T k (fun c u => IsFrameForm col ↑c u)
        (fun c hc => exists_frameForm k col hcol c hc)
        (fun c _ u u' hu hu' => hu.unique hu' ▸ (T.rel _).refl u)
        (fun a ha _ c hc u hu => hu.rel_one hT ⟨a, k.pos.trans_le ha⟩ hc)
        (fun p hp q hq u v w hu hv hw => by
          obtain ⟨z, hz, huv⟩ := hframe k k hp hq hu hv
          refine (T.rel _).trans (hrel (Nat.succ_pos _) (hsplit k hp hq hw hz))
            ((T.rel _).symm ?_)
          exact T.rel_antitone (show (k : ℕ) + 1 ≤ (k : ℕ) + k by have := k.pos; omega)
            (hrel (by have := k.pos; omega) huv))
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h => absurd h hcol⟩
  choose φ hφ using @key
  exact ⟨φ, hφ⟩

/-- **The surgery map of a degree**: it is onto the classes of the degree and the lowest terms of
the values undo it, where surgeries may be undone, single surgeries on the product are caps of
braids with classes of trees, tangles of leaves decompose into frames, forms multiply with their
braids, maps of braids carry restricted and doubled leaves, and values of cuts do not depend on
the cut. -/
theorem exists_surgeryMap_of_rows (hT : IsYFiltration T) (k : ℕ+)
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ} (hω : IsIntersectionForm ω)
    {Z : Cylinder g → SymplecticJacobi.Series (RationalHomology g)}
    (hZ : ∀ x, ∃ u, IsYValue Φ x u ∧
      Z x = SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel u)
    (hsymm : ∀ (l : ℕ+) {M N : Cobordism g g}, M.IsYkSurgery l N →
      Relation.ReflTransGen (fun a b : CobordismClass g g => ∃ A B : Cobordism g g,
        Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYkSurgery l B) (Quot.mk _ N) (Quot.mk _ M))
    (hleg : ∀ {M D : Cobordism g g}, Quot.mk _ M = (1 : Cylinder g).1 →
      M.IsYkSurgery k D → ∃ (m : ℕ) (R : LagrangianClass g (g + m))
        (X X₁ : LagrangianClass m 0) (c : ↥(PureBraidGroup m)),
        (c ∈ pureLCS m k ∧
          infinitesimalClass ℚ k c ∈ Submodule.span ℚ (treeElements ℚ m k)) ∧
        IsSlotCap ↑c X ∧ IsSlotCap 1 X₁ ∧ withCap R X₁ = idClass g ∧
        YkEquivalent ((k : ℕ) + 1) (Quot.mk _ D) (withCap R X).1)
    (hdecomp : ∀ {m : ℕ} {R : LagrangianClass g (g + m)} {X₁ : LagrangianClass m 0}
      (S : FramedTangleB (g + (g + m)) 0), IsPresentedClass S R.1 → IsSlotCap 1 X₁ →
      withCap R X₁ = idClass g →
      ∃ (n : ℕ) (col : Fin n → LeafSite g n) (π : Fin n → Fin m)
        (ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)),
        IsFramePlaces col ∧
        (∀ s t : Fin m, s < t → infinitesimalClass ℚ 0 (ψ (pureA s t)) =
          ∑ a ∈ strandsOver π s, ∑ b ∈ strandsOver π t, genFamily ℚ a b) ∧
        ∀ (c : ↥(PureBraidGroup m)) (X : LagrangianClass m 0)
          (Rf : LagrangianClass g (g + n)) (X' : LagrangianClass n 0),
          c ∈ pureLCS m k → IsSlotCap ↑c X → IsFrame col Rf → IsSlotCap ↑(ψ c) X' →
          YkEquivalent ((k : ℕ) + 1) (withCap R X).1 (withCap Rf X').1)
    (hframe : ∀ (i j : ℕ+) {m n : ℕ} {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
      {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {u v : Cylinder g},
      c ∈ pureLCS m i → d ∈ pureLCS n j → IsFrameForm col c u → IsFrameForm col' d v →
      ∃ w : Cylinder g, IsFrameForm (besideSites col col') (besideBraid c d) w ∧
        YEquivalent ((i : ℕ) + j) (u * v) w)
    (hsplit : ∀ (k : ℕ+) {m : ℕ} {col : Fin m → LeafSite g m}
      {c d : ↥(PureBraidGroup m)} {u w : Cylinder g},
      c ∈ pureLCS m k → d ∈ pureLCS m k → IsFrameForm col ↑(c * d) u →
      IsFrameForm (besideSites col col) (besideBraid c d) w → YEquivalent ((k : ℕ) + 1) u w)
    (hrename : ∀ {m} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin ((k : ℕ) + 2) → Fin m), Function.Injective f →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m,
        (∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) →
        HasLeafMap T k θ (fun a => (col (f a)).restrict f) col)
    (hring : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) (i : Fin ((k : ℕ) + 2))
      (u : LeafSite g ((k : ℕ) + 2)), IsFramePlaces col → col i = .free 0 → u.IsRing →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
          ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
        HasLeafMap T k θ col
          (doubleLeaf col i (u.move Fin.castSucc) (u.flip.move Fin.castSucc)))
    (hfree : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) (i : Fin ((k : ℕ) + 2))
      (t t' : ℤ), IsFramePlaces col → col i = .free (t + t') →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
          ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
        HasLeafMap T k θ col (doubleLeaf col i (.free t) (.free t')))
    (hpair : ∃ t : ℤ, t ≠ 0 ∧ ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2))
      (i : Fin ((k : ℕ) + 2)), IsFramePlaces col → col i = .free t →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
          ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
        HasLeafMap T k θ col
          (doubleLeaf col i (.pair (Fin.last _) true) (.pair i.castSucc true)))
    (hpairs : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2))
      (a b : Fin ((k : ℕ) + 2)), IsFramePlaces col → a ≠ b → col a = .free 0 → col b = .free 0 →
      ∀ (θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆
          DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1))
        (θ' : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1) →ₗ⁅ℚ⁆
          DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2 + 1 + 1)),
        (∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling a) p,
          ∑ y ∈ strandsOver (doubling a) q, genFamily ℚ x y) →
        (∀ p q, p ≠ q → θ' (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling b.castSucc) p,
          ∑ y ∈ strandsOver (doubling b.castSucc) q, genFamily ℚ x y) →
        HasLeafMap T k (θ'.comp θ) col (doublePair col a b))
    (hcut : ∀ φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) →
        DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] RationalAssociatedGraded T,
      (∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
        ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
          φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu) →
      RestrictsTrees φ k → DoublesTrees φ k →
      ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g) y y',
        IsCutValue (φ (n := (k : ℕ) + 2)) LeafSite.colour (fun a => .pair a true) G col y →
        IsCutValue (φ (n := (k : ℕ) + 2)) LeafSite.colour (fun a => .pair a true) G col y' →
        y = y') :
    ∃ S : connectedStrutless g k →ₗ[ℚ] RationalAssociatedGraded T,
      LinearMap.range S = Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} ∧
      ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
        (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) → ∀ d, e (S d) =
          (SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel
            d.1).component k := by
  obtain ⟨hex, huniq, hcomp, hid⟩ := lmoValueLaws hA hΦ
  have hlink : ReadsLinking Φ := readsLinking hA hΦ
  obtain ⟨φ, hφ⟩ := exists_formMaps hT k hframe hsplit
  have hform : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
      ∃ u : Cylinder g, T.rel k u 1 ∧ IsFrameForm col ↑c u := fun col hcol c hc => by
    obtain ⟨u, hu⟩ := exists_frameForm k col hcol c hc
    exact ⟨u, hu.rel_one hT k hc, hu⟩
  have hres : RestrictsTrees φ k := restrictsTrees_of_leafMaps k φ hφ hform hrename
  have hdbl := doublesTrees_of_leafMaps k φ hφ hform hring hfree hpair hpairs
  have hspans := rationalClass_mem_span_cutValue hT k hsymm
    (fun _ _ => Cobordism.exists_transfer) hleg exists_tangle_of_withCap hdecomp exists_isFrame
    exists_isSlotCap φ hφ hres hdbl
  obtain ⟨β, hβ⟩ := exists_isGraphRule_of_cutValues (Z := Z) (ω := ω) (T := T) k φ
    (hcut φ hφ hres hdbl) hspans fun L _ G col y _ hs hy =>
      cutValue_spec hA hΦ hlink hex huniq hid hcomp
        (fun _ _ c L z hcL hz => sub_expStruts_mem_iFilter_of_isLMOValue hA hΦ hlink c L z hcL hz)
        k rfl (fun _ _ h => h.hasLinking)
        (fun _ _ _ hR hX => congrArg Subtype.val (hR.withCap_trivial hX)) φ
        (fun col hcol c hc => by
          obtain ⟨u, hu, h⟩ := hform col hcol c hc
          exact ⟨u, hu, h, hφ col hcol c hc u hu h⟩)
        hω hZ hs hy
  exact exists_surgeryMap_of_graphRule k hβ

end FiniteTypeFoundations.CylinderLie

end

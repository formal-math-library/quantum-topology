/-
The relation of the Gauss sums from two open books of the 3-sphere.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.BookNumber
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Categorical
import Canon.DefectTQFT.Orbifold.Closure.Proofs.SphereBooks.ClosedSum
import Canon.DefectTQFT.Orbifold.Closure.Proofs.SphereBooks.Presentations
import Canon.DefectTQFT.Orbifold.Closure.Proofs.SphereNumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookVertices
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.DualPipes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SurgerySum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterRow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeRow

/-!
# The Gauss sums from two open books of the 3-sphere

A book with at least two slots that absorbs the closing of its row has as trace `φ⁻⁸` times that
of the braid on pipes of the duals.  With one slot chosen on each component this is a weighting of
the system of the book, and the sum over the colours runs over their duals.  So the number of the
books of a manifold is a power of `c = φ⁴ tr ψ⁴` times the surgery sum of `C_A` with the factor
of `C`.  The surgery sum with the factor of `C_A` is the value of the manifold, so two books of the
3-sphere with signatures that differ by one relate the Gauss sums.

## Main results

* `FurtherProofs.Orbifold.letterOp_rowClose_crossing`: the letters on the closed row.
* `FurtherProofs.Orbifold.exists_bookOp_eq`: the trace of a book.
* `FurtherProofs.Orbifold.gaussSum_relation_of_excursion`: the relation of the Gauss sums.
-/

open Set CategoryTheory MonoidalCategory TensorCat DGGPR
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookWord excursion allLetters)
open ReshetikhinTuraev (Component surgeryFactor anomalyFactor)
open ReshetikhinTuraev.braidClosureValue (signature)
open FieldTheoryResults.Orbifold
open scoped Manifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **Every letter carries the closed row to the crossing of its slots.** -/
theorem letterOp_rowClose_crossing {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
    (D : SpecialOrbifoldDatum k θ) {n : ℕ} (a : Fin (n - 1) × Bool) (sl : Fin n → C) :
    letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
      rowClose D (sl ∘ adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2
        (a := fun s => pipeObject D ((sl s)ᘁ : C))
        (b := fun s => pipeObject D (((sl ∘ adjSwap n a.1) s)ᘁ : C)) fun _ => rfl) :=
  match a with
  | (i, true) => letterOp_rowClose D i sl
  | (i, false) => letterOpBelow_rowClose D i sl

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The components of a book are numbered by their bases. -/
theorem mk_base {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {base : Fin m → Fin n}
    {ec : Fin m ≃ Component w}
    (hec : ∀ i, (Braid.strandPerm w).SameCycle (base (ec.symm (Component.mk w i))) i) (j : Fin m) :
    Component.mk w (base j) = ec j := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep (ec j)
  have h : ec.symm (Component.mk w a) = j := (congrArg ec.symm ha).trans (ec.symm_apply_apply j)
  exact (Quotient.sound (h ▸ hec a) : Component.mk w (base j) = Component.mk w a).trans ha

/-- **The number of a book** whose excursion absorbs the closing of the row: for some weighting of
its system, the weights of the vertices times the surgery sum of its operator are a power of
`φ⁴ tr ψ⁴` times the surgery sum of `C_A`. -/
theorem exists_bookOp_eq (hC : IsModular k θ) (hD : D.IsSimple)
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    {W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)} [ConnectedSpace W.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary W.carrier = ∅) {n : ℕ} (hn : 2 ≤ n)
    {w : List (Fin (n - 1) × Bool)} {ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1}}
    (P : Presentation ν w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      W.orientation (ContinuousMap.const W.carrier PUnit.unit))
    (habs : ∀ (sl : Fin n → C) (hj : (excursion (allLetters n)).length ≤ (bookWord w).length),
      rowClose D (stageSlots w sl (excursion (allLetters n)).length) ≫ rowOpen D _ ≫
          lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj)
    {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
    (ec : Fin P.m ≃ Component w)
    (hec : ∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) :
    ∃ u, IsCentreWeighting (P.system hh hB) u ∧
      systemFactor D (P.system hh hB) *
          ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
            endScalar k (ribbonTrace θ (bookOp θ D.T
              (fun i => (col (ec.symm (Component.mk w i))).out)
              (fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i))
              fun j => datumCoupon D ((P.system hh hB).positive j) (u j))) =
        (((D.phi ^ 4 : kˣ) : k) *
          endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) ^
            (P.m + 1) * closedSum (orbifoldTwist D) w ec := by
  have := hC.1.1
  -- one slot of every component, and the weighting it gives
  let s : Component w → Fin n := fun c => (Braid.strandPerm w).symm (P.base (ec.symm c))
  have hs : ∀ c, Component.mk w (s c) = c := fun c => (mk_strandPerm_symm w _).trans
    ((mk_base hec (ec.symm c)).trans (ec.apply_symm_apply c))
  refine ⟨bookExponent w (bindingExponent w (rowChoice w s)), fun p hp => ?_, ?_⟩
  · have he : Homeomorph.refl W.carrier '' ((𝓡∂ (2 + 1)).boundary W.carrier) =
        (𝓡∂ (2 + 1)).boundary W.carrier := Set.image_id _
    refine (centreShare_map (P.system hh hB) _ he _ p).symm.trans
      (isCentreWeighting_bookExponent P hh hB (boundClass_rowChoice hs) hB
        (Homeomorph.refl W.carrier) he p ?_)
    obtain ⟨t, a, b, hab, rfl⟩ := (P.system hh hB).mem_edgeCentres.1 hp
    exact ((P.system hh hB).map _ he).mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩
  -- the trace of the book is that of the braid on pipes
  have hbij := TensorCat.IsFusion.unit_end (k := k) (C := C)
  let pipes (col : Fin P.m → TensorCat.SimpleClass C) : k :=
    endScalar k (ribbonTrace θ ((slotsMap (slotBeads (Braid.strandPerm w).symm
        (fun i => ec.symm (Component.mk w i)) P.base
        (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
        fun j => ⟨pipeObject D ((col j).outᘁ : C),
          weightEndo (pipeHomEquiv D ((col j).outᘁ : C))⟩) ≫
      slotBraid w (fun i => pipeObject D ((col (ec.symm (Component.mk w i))).outᘁ : C)) ≫
        𝟙 _).1 ≫
    (slotsObj fun i => pipeObject D ((col (ec.symm (Component.mk w i))).outᘁ : C)).weightSq))
  have hcol : ∀ col : Fin P.m → TensorCat.SimpleClass C,
      ((D.phi ^ 4 : kˣ) : k) ^ 2 * endScalar k (ribbonTrace θ (bookOp θ D.T
        (fun i => (col (ec.symm (Component.mk w i))).out)
        (fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i))
        fun j => datumCoupon D ((P.system hh hB).positive j)
          (bookExponent w (bindingExponent w (rowChoice w s)) j))) =
      pipes col :=
    fun col => by
    let sl : Fin n → C := fun i => (col (ec.symm (Component.mk w i))).out
    have hsl : ∀ i, sl (Braid.strandPerm w i) = sl i := fun i =>
      congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i)
    have hf : bookOp θ D.T sl hsl (fun j => datumCoupon D ((P.system hh hB).positive j)
          (bookExponent w (bindingExponent w (rowChoice w s)) j)) =
        bookOp θ D.T sl hsl (pageFlips D w) ≫
          rowLines (bindingWeight w D (rowChoice w s)) sl ≫ 𝟙 _ := by
      rw [Category.comp_id, bookOp_rowLines θ hn]
      exact congrArg (bookOp θ D.T _ _) (funext fun j => datumCoupon_bookExponent D w _ j)
    refine (congrArg (fun f => _ * endScalar k (ribbonTrace θ f)) hf).trans ?_
    refine endScalar_bookOp D hbij (isRibbon_orbifoldTwist D hD) hn ec P.base hec
      (fun j => (col j).out) (letterOp_rowClose_crossing D) habs (𝟙 _) (𝟙 _) ?_
    rw [Category.id_comp, endsInside_id, Category.comp_id]
  -- the colours run over the duals
  have e : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C) := fun a =>
    eqToIso (congrArg (fun b : TensorCat.SimpleClass C => b.out)
      (SimpleClass.dual_involutive k a).symm) ≪≫
      (SimpleClass.nonempty_dual_out_iso k (SimpleClass.dual k a)
        ((SimpleClass.dual k a).outᘁ : C)).some
  have hdual := sum_dualPipes (D := D) hC.1.2 e w (fun i => ec.symm (Component.mk w i)) P.base
    (fun i => congrArg ec.symm (mk_strandPerm_symm w i)) (r := 0) Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  -- the sum over pipes is that of `C_A`
  have hsum := sum_slotTrace_weightEndo hC hD (fun a => pipeObject D a.out)
    (fun a => pipeHomEquiv D a.out) (fun a _ _ u f => pipeHomEquiv_naturality u f) w
    (fun i => ec.symm (Component.mk w i)) P.base
    (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
    (fun j => (congrArg ec.symm (mk_base hec j)).trans (ec.symm_apply_apply j))
    (fun i => (hec i).inv) (fun W => 𝟙 (slotsObj W))
    fun g => by rw [Category.id_comp, Category.comp_id]
  rw [mul_pow, mul_assoc]
  refine Eq.trans ?_ (congrArg (((D.phi ^ 4 : kˣ) : k) ^ (P.m + 1) * ·) (hdual.symm.trans
    (hsum.trans ?_)))
  · rw [systemFactor_system P hh hB D ec, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    change _ = _ * (_ * pipes col)
    rw [← hcol]
    ring
  · simp only [Category.comp_id]
    rfl

/-- **The relation of the Gauss sums**, when the excursions of the books with at least two slots
absorb the closing of the row. -/
theorem gaussSum_relation_of_excursion (hC : IsModular k θ) {r : k}
    (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple) [Fintype (TensorCat.SimpleClass C)]
    (habs : ∀ {n : ℕ}, 2 ≤ n → ∀ (w : List (Fin (n - 1) × Bool)) (sl : Fin n → C)
      (hj : (excursion (allLetters n)).length ≤ (bookWord w).length),
      rowClose D (stageSlots w sl (excursion (allLetters n)).length) ≫ rowOpen D _ ≫
          lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj) :
    gaussSum k (orbifoldTwist D) (-1) *
        (((D.phi ^ 4 : kˣ) : k) *
          endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1) := by
  classical
  have := hC.1.1
  obtain ⟨-, hA, -, hdim, ⟨Z⟩, ⟨Z'⟩⟩ := exists_structure (D := D) hC hr hD
  have : Finite (TensorCat.SimpleClass D.CrossingObject) := hA.2.1
  let _ := Fintype.ofFinite (TensorCat.SimpleClass D.CrossingObject)
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := isFusion_crossingObject D hD
  set c := ((D.phi ^ 4 : kˣ) : k) *
    endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) with hc
  -- the 3-sphere without ribbons
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface D.CrossingObject)
      DecoratedSurface.empty := DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0
  have hX : ConnectedSpace X.toBordismB.carrier := connectedSpace_plain_sphere
  have hB : (𝓡∂ (2 + 1)).boundary X.toBordismB.carrier = ∅ := by
    rw [X.toBordismB.boundary_eq, eq_empty_of_isEmpty {p : _ | _}, image_empty, image_empty,
      union_empty]
  obtain ⟨T, hT, -, hZ⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z'.isGraphTQFT X hX
  have hTe : T.figure = (∅, ∅) := Eq.trans hT (CobordismGraph.figure_withoutRibbons rfl rfl _)
  -- the numbers of its books in both categories
  let ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1} :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨z, hz⟩ := exists_bookNumber (D := D) hC hr Z X.toBordismB hB ν
    (ContinuousMap.const X.toBordismB.carrier PUnit.unit)
  have hbook : ∀ {n : ℕ}, 2 ≤ n → ∀ {w : List (Fin (n - 1) × Bool)}
      (P : Presentation ν w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
        X.toBordismB.orientation (ContinuousMap.const X.toBordismB.carrier PUnit.unit)),
      ∃ F : k, c ^ (P.m + 1) * surgeryFactor k θ r (signature w) P.m * F = z ∧
        Z'.unit.hom ≫ Z'.map X ≫ Z'.unit.inv =
          (surgeryFactor k (orbifoldTwist D) (D.sqrtDim r) (signature w) P.m * F) •
            𝟙 (𝟙_ (ModuleCat.{v} k)) := by
    intro n hn w P
    obtain ⟨ec, hec, hval⟩ := exists_isGraphInvariant_closedSum hA hdim P T hTe
    obtain ⟨Cs, h, hh, hnum⟩ := hz n w _ _ P
    obtain ⟨u, hu, hsum⟩ := exists_bookOp_eq hC hD hB hn P (habs hn w) hh ec hec
    obtain ⟨ec', hec', hP⟩ := hnum u hu
    obtain rfl : ec' = ec := Equiv.ext fun j => (mk_base hec' j).symm.trans (mk_base hec j)
    refine ⟨closedSum (orbifoldTwist D) w ec', ?_, (hZ _ hval).trans ?_⟩
    · rw [← hP]
      linear_combination -(surgeryFactor k θ r (signature w) P.m) * hsum
    · rw [show X.weight = 0 from rfl, anomalyFactor, zpow_zero, one_mul]
  -- two books with signatures that differ by one
  have hσ₀ : signature hopfWord = 0 := ReshetikhinTuraev.signature_linkingMatrix_hopf
  have hσ₁ : signature ([(0, true)] : List (Fin (2 - 1) × Bool)) = 0 + 1 :=
    ReshetikhinTuraev.signature_linkingMatrix_pos_kink
  obtain ⟨P₀⟩ := nonempty_presentation_sphere ν isClosureSurgery_hopfWord
  obtain ⟨P₁⟩ := nonempty_presentation_sphere ν Braid.isClosureSurgery_pos_kink_sphere
  obtain ⟨F₀, hz₀, hF₀⟩ := hbook le_rfl P₀
  obtain ⟨F₁, hz₁, hF₁⟩ := hbook le_rfl P₁
  rw [hσ₀] at hz₀ hF₀
  rw [hσ₁] at hz₁ hF₁
  have hne := map_plain_sphere_ne_zero hA hdim Z'
  refine gaussSum_mul_eq_of_signatures
    (mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero)
    (right_ne_zero_of_mul (hC.gaussSum_mul_gaussSum k ▸ (hC.isUnit_premodularDim k).ne_zero))
    (right_ne_zero_of_mul (hA.gaussSum_mul_gaussSum k ▸ (hA.isUnit_premodularDim k).ne_zero))
    (hz₁.trans hz₀.symm) ?_ fun h => hne (hF₀.trans ((congrArg (· • _) h).trans (zero_smul _ _)))
  have h := congrArg (fun f => f.hom (1 : k)) (hF₁.symm.trans hF₀)
  exact (mul_one _).symm.trans (h.trans (mul_one _))

end FurtherProofs.Orbifold

end

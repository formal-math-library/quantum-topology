/-
The structure cells of the bordism bicategory keep real points.
-/
import Canon.Lemmas.Bordism.CircleBalance
import Canon.Lemmas.BordismPresentation.Model.RealPoints
import Canon.Lemmas.BordismPresentation.Model.StructureDiffeos

/-!
# The structure cells keep real points

The composites, whiskerings, associators and unitors of the bordism bicategory keep the real
points of the bordisms, and so do the cells of diffeomorphisms: the comparisons of cylinders of
composites and of disjoint unions of diffeomorphisms which carry real points to real points, and
the cells of squares whose map of manifolds does so.

## Main results

* `keeps_comp`, `keeps_whiskerLeft`, `keeps_whiskerRight`, `keeps_associator`,
  `keeps_leftUnitor`: the cells of the bicategory.
* `keeps_companionComp`, `keeps_companionSum`, `keeps_cell`, `keeps_sumGlueDiffeo`,
  `keeps_squareCell`, `keeps_compareMarks`: the cells of
  diffeomorphisms and of disjoint unions.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {X Y Z W X' Y' Z' : CobBicat m}

section Bicategory

variable {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RZ : Set Z.as.carrier}
  {RW : Set W.as.carrier} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h : Z ⟶ W}
  {Rf : Set (BordismB.carrier f)} {Rf' : Set (BordismB.carrier f')}
  {Rg : Set (BordismB.carrier g)} {Rg' : Set (BordismB.carrier g')}
  {Rh : Set (BordismB.carrier h)}

/-- A composite of cells which keep the real points keeps them. -/
theorem keeps_comp {f'' : X ⟶ Y} {Rf'' : Set (BordismB.carrier f'')} {a : f ⟶ f'} {b : f' ⟶ f''}
    (ha : Keeps Rf Rf' a) (hb : Keeps Rf' Rf'' b) : Keeps Rf Rf'' (a ≫ b) :=
  ha.vcomp hb

/-- The inverse of an invertible cell which keeps the real points keeps them. -/
theorem keeps_inv (e : f ≅ f') (he : Keeps Rf Rf' e.hom) : Keeps Rf' Rf e.inv :=
  he.inverse e.hom_inv_id

/-- Whiskering on the left keeps the real points. -/
theorem keeps_whiskerLeft (hf : IsRealSet RX RY f Rf) (hg : IsRealSet RY RZ g Rg)
    (hg' : IsRealSet RY RZ g' Rg') {a : g ⟶ g'} (ha : Keeps Rg Rg' a) :
    Keeps (glueSet Rf Rg) (glueSet Rf Rg') (f ◁ a) :=
  Keeps.hglue hf hf hg hg' (keeps_id Rf) ha

/-- Whiskering on the right keeps the real points. -/
theorem keeps_whiskerRight (hf : IsRealSet RX RY f Rf) (hf' : IsRealSet RX RY f' Rf')
    (hg : IsRealSet RY RZ g Rg) {a : f ⟶ f'} (ha : Keeps Rf Rf' a) :
    Keeps (glueSet Rf Rg) (glueSet Rf' Rg) (a ▷ g) :=
  Keeps.hglue hf hf' hg hg ha (keeps_id Rg)

/-- The associator keeps the real points. -/
theorem keeps_associator (hf : IsRealSet RX RY f Rf) (hg : IsRealSet RY RZ g Rg)
    (hh : IsRealSet RZ RW h Rh) :
    Keeps (glueSet (glueSet Rf Rg) Rh) (glueSet Rf (glueSet Rg Rh)) (α_ f g h).hom :=
  keeps_assoc hf hg hh

/-- The left unitor keeps the real points. -/
theorem keeps_leftUnitor (hf : IsRealSet RX RY f Rf) :
    Keeps (glueSet (segmentSet RX) Rf) Rf (λ_ f).hom :=
  keeps_leftUnit hf

end Bicategory

section Diffeos

/-- The real points of a companion: the segments over the real points. -/
abbrev companionSet (φ : Tight X Y) (RX : Set X.as.carrier) :
    Set (BordismB.carrier (companion φ)) :=
  segmentSet RX

/-- A companion has the segments over the real points as real points. -/
theorem isRealSet_companion {RX : Set X.as.carrier} {RY : Set Y.as.carrier} (φ : Tight X Y)
    (hφ : ∀ x, φ.1 x ∈ RY ↔ x ∈ RX) : IsRealSet RX RY (companion φ) (companionSet φ RX) :=
  isRealSet_ofDiffeo φ.1 φ.2 hφ

/-- Absorbing a companion on the right keeps the real points. -/
theorem keeps_outUnit {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RY' : Set Y'.as.carrier}
    {f : X ⟶ Y} {Rf : Set (BordismB.carrier f)} (ψ : Tight Y Y') (hψ : ∀ y, ψ.1 y ∈ RY' ↔ y ∈ RY)
    (hf : IsRealSet RX RY f Rf) :
    Keeps (T := BordismB.readOut f ψ) (glueSet Rf (companionSet ψ RY)) Rf (outUnit ψ f).hom := by
  refine keeps_ofDiffeo _ fun x => ?_
  rcases glue_cases f (companion ψ) x with ⟨q, rfl⟩ | ⟨c, rfl⟩
  · refine Iff.trans ?_ (glueL_mem_glueSet hf (isRealSet_companion ψ hψ) q).symm
    exact (Iff.of_eq (congrArg (· ∈ Rf) (rightUnitDiffeo_glueL f one_pos q))).trans
      (collarTwist_outCollar_mem hf _ q)
  · refine Iff.trans ?_ (glueR_mem_glueSet hf (isRealSet_companion ψ hψ) c).symm
    exact (Iff.of_eq (congrArg (· ∈ Rf) (rightUnitDiffeo_glueR f one_pos c))).trans
      (hf.outCollar_mem _ _)

/-- Absorbing a companion on the left carries real points exactly to real points. -/
theorem absorbDiffeo_mem_iff {RX : Set X.as.carrier} {RY : Set Y.as.carrier}
    {RX' : Set X'.as.carrier} {g : X ⟶ Y} {Rg : Set (BordismB.carrier g)} (φ : Tight X' X)
    (hφ : ∀ x, φ.1 x ∈ RX ↔ x ∈ RX') (hg : IsRealSet RX RY g Rg)
    (x : (glue (BordismB.ofDiffeo φ.1 φ.2) g).carrier) :
    absorbDiffeo φ g x ∈ Rg ↔ x ∈ glueSet (companionSet φ RX') Rg := by
  rcases glue_cases (companion φ) g x with ⟨c, rfl⟩ | ⟨q, rfl⟩
  · refine Iff.trans ?_ (glueL_mem_glueSet (isRealSet_companion φ hφ) hg c).symm
    obtain ⟨⟨v, z⟩, rfl⟩ := (cylinderDiffeomorph X'.as).symm.surjective c
    refine (Iff.of_eq (congrArg (· ∈ Rg) (absorbDiffeo_glueL φ g v z))).trans
      ((hg.inCollar_mem _ _).trans ((hφ z).trans ?_))
    exact Iff.of_eq (congrArg (fun w => (Prod.snd w : X'.as.carrier) ∈ RX')
      ((cylinderDiffeomorph X'.as).apply_symm_apply (v, z)).symm)
  · refine Iff.trans ?_ (glueR_mem_glueSet (isRealSet_companion φ hφ) hg q).symm
    exact (Iff.of_eq (congrArg (· ∈ Rg) (absorbDiffeo_glueR φ g q))).trans
      (collarTwist_inCollar_mem hg _ q)

/-- Absorbing a companion on the left keeps the real points. -/
theorem keeps_inUnit {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RX' : Set X'.as.carrier}
    {g : X ⟶ Y} {Rg : Set (BordismB.carrier g)} (φ : Tight X' X) (hφ : ∀ x, φ.1 x ∈ RX ↔ x ∈ RX')
    (hg : IsRealSet RX RY g Rg) :
    Keeps (T := BordismB.readIn g φ) (glueSet (companionSet φ RX') Rg) Rg (inUnit φ g).hom := by
  rw [inUnit_eq_mapCyl]
  exact keeps_ofDiffeo _ (absorbDiffeo_mem_iff φ hφ hg)

/-- The comparison with the cylinder of a composite keeps the real points. -/
theorem keeps_companionComp {RX : Set X.as.carrier} {RY : Set Y.as.carrier}
    {RZ : Set Z.as.carrier} (φ : Tight X Y) (ψ : Tight Y Z) (hφ : ∀ x, φ.1 x ∈ RY ↔ x ∈ RX)
    (hψ : ∀ y, ψ.1 y ∈ RZ ↔ y ∈ RY) :
    Keeps (glueSet (companionSet φ RX) (companionSet ψ RY)) (companionSet (φ.trans ψ) RX)
      (companionComp φ ψ).hom := by
  rw [companionComp_hom]
  exact keeps_outUnit ψ hψ (isRealSet_companion φ hφ)

/-- The comparison with the cylinder of a disjoint union keeps the real points. -/
theorem keeps_companionSum (RX : Set X.as.carrier) (RY : Set Y.as.carrier) (φ : Tight X X')
    (ψ : Tight Y Y') :
    Keeps (S := homSum (companion φ) (companion ψ))
      (sumSet (companionSet φ RX) (companionSet ψ RY))
      (companionSet (φ.sum ψ) {x | Sum.elim (· ∈ RX) (· ∈ RY) x}) (companionSum φ ψ).hom := by
  rw [companionSum_hom]
  refine keeps_ofDiffeo _ fun x => ?_
  rcases x with c | c <;> rfl

/-- The change of cylinders along an equation of diffeomorphisms keeps the real points. -/
theorem keeps_eqToHom {φ ψ : Tight X Y} (h : φ = ψ) (R : Set X.as.carrier) :
    Keeps (S := companion φ) (T := companion ψ) (companionSet φ R) (companionSet ψ R)
      (eqToHom (congrArg companion h)) := by
  subst h
  exact keeps_id _

/-- The cell of a square keeps the real points when its map of manifolds does. -/
theorem keeps_cell {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RX' : Set X'.as.carrier}
    {RY' : Set Y'.as.carrier} {f : X ⟶ Y} {g : X' ⟶ Y'} {Rf : Set (BordismB.carrier f)}
    {Rg : Set (BordismB.carrier g)} (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ))
    (hφ : ∀ x, φ.1 x ∈ RX' ↔ x ∈ RX) (hψ : ∀ y, ψ.1 y ∈ RY' ↔ y ∈ RY)
    (hf : IsRealSet RX RY f Rf) (hg : IsRealSet RX' RY' g Rg)
    (hp : ∀ x, p x ∈ Rg ↔ x ∈ Rf) :
    Keeps (glueSet Rf (companionSet ψ RY)) (glueSet (companionSet φ RX) Rg) (cell φ ψ p).hom :=
  keeps_comp (keeps_outUnit ψ hψ hf) (keeps_comp (keeps_ofDiffeo p hp)
    (keeps_inv (inUnit φ g) (keeps_inUnit φ hφ hg)))

/-- The cell of a diffeomorphism of bordisms over diffeomorphisms of their ends keeps the real
points when the diffeomorphism does. -/
theorem keeps_squareCell {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RX' : Set X'.as.carrier}
    {RY' : Set Y'.as.carrier} {f : X ⟶ Y} {g : X' ⟶ Y'} {Rf : Set (BordismB.carrier f)}
    {Rg : Set (BordismB.carrier g)} {φ : Tight X X'} {ψ : Tight Y Y'} (e : CoreDiffeo f g)
    (h : BordismB.IsOver φ.1 ψ.1 e) (hφ : ∀ x, φ.1 x ∈ RX' ↔ x ∈ RX)
    (hψ : ∀ y, ψ.1 y ∈ RY' ↔ y ∈ RY) (hf : IsRealSet RX RY f Rf) (hg : IsRealSet RX' RY' g Rg)
    (he : ∀ x, e x ∈ Rg ↔ x ∈ Rf) :
    Keeps (glueSet Rf (companionSet ψ RY)) (glueSet (companionSet φ RX) Rg)
      (squareCell e h).hom :=
  keeps_cell φ ψ _ hφ hψ hf hg fun x =>
    (Iff.of_eq (congrArg (· ∈ Rg) (squareDiffeo_apply (isCellMap_of_isOver h) x))).trans (he x)

/-- The comparison of a composite of marked cylinders keeps the real points. -/
theorem keeps_markComp {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RZ : Set Z.as.carrier}
    {f : X ⟶ Y} {g : Y ⟶ Z} {Rf : Set (BordismB.carrier f)} {Rg : Set (BordismB.carrier g)}
    {φ : Tight X Y} {ψ : Tight Y Z} (i : f ≅ companion φ) (j : g ≅ companion ψ)
    (hφ : ∀ x, φ.1 x ∈ RY ↔ x ∈ RX) (hψ : ∀ y, ψ.1 y ∈ RZ ↔ y ∈ RY)
    (hf : IsRealSet RX RY f Rf) (hg : IsRealSet RY RZ g Rg)
    (hi : Keeps Rf (companionSet φ RX) i.hom) (hj : Keeps Rg (companionSet ψ RY) j.hom) :
    Keeps (glueSet Rf Rg) (companionSet (φ.trans ψ) RX) (markComp i j).hom :=
  keeps_comp (keeps_whiskerRight hf (isRealSet_companion φ hφ) hg hi)
    (keeps_comp (keeps_whiskerLeft (isRealSet_companion φ hφ) hg (isRealSet_companion ψ hψ) hj)
      (keeps_companionComp φ ψ hφ hψ))

/-- The comparison of a disjoint union of marked cylinders keeps the real points. -/
theorem keeps_markSum {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {Rf : Set (BordismB.carrier f)} {Rg : Set (BordismB.carrier g)} {φ : Tight X X'}
    {ψ : Tight Y Y'} (i : f ≅ companion φ) (j : g ≅ companion ψ)
    (hi : Keeps Rf (companionSet φ RX) i.hom) (hj : Keeps Rg (companionSet ψ RY) j.hom) :
    Keeps (S := homSum f g) (sumSet Rf Rg)
      (companionSet (φ.sum ψ) {x | Sum.elim (· ∈ RX) (· ∈ RY) x}) (markSum i j).hom :=
  (hi.sum hj).vcomp (keeps_companionSum RX RY φ ψ)

/-- The comparison of two marked cylinders keeps the real points. -/
theorem keeps_compareMarks {RX : Set X.as.carrier} {f g : X ⟶ Y}
    {Rf : Set (BordismB.carrier f)} {Rg : Set (BordismB.carrier g)} {φ ψ : Tight X Y}
    (i : f ≅ companion φ) (j : g ≅ companion ψ) (h : φ = ψ)
    (hi : Keeps Rf (companionSet φ RX) i.hom) (hj : Keeps Rg (companionSet ψ RX) j.hom) :
    Keeps Rf Rg (compareMarks i j h).hom :=
  keeps_comp hi (keeps_comp (keeps_eqToHom h RX) (keeps_inv j hj))

end Diffeos

section Sums

variable {RX : Set X.as.carrier} {RY : Set Y.as.carrier} {RZ : Set Z.as.carrier}
  {RX' : Set X'.as.carrier} {RY' : Set Y'.as.carrier} {RZ' : Set Z'.as.carrier}
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
  {Rf : Set (BordismB.carrier f)} {Rg : Set (BordismB.carrier g)}
  {Rf' : Set (BordismB.carrier f')} {Rg' : Set (BordismB.carrier g')}

/-- Regrouping a gluing of disjoint unions keeps the real points. -/
theorem keeps_sumGlueDiffeo (hf : IsRealSet RX RY f Rf) (hg : IsRealSet RY RZ g Rg)
    (hf' : IsRealSet RX' RY' f' Rf') (hg' : IsRealSet RY' RZ' g' Rg') :
    Keeps (glueSet (sumSet Rf Rf') (sumSet Rg Rg')) (sumSet (glueSet Rf Rg) (glueSet Rf' Rg'))
      (Class.ofDiffeo (sumGlueDiffeo f f' g g')) := by
  refine keeps_ofDiffeo _ fun x => ?_
  rcases glue_cases (BordismB.sum f f') (BordismB.sum g g') x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [glueL_mem_glueSet (hf.sum hf') (hg.sum hg')]
    rcases w with w | w
    · rw [sumGlueDiffeo_glueL_inl]; exact glueL_mem_glueSet hf hg w
    · rw [sumGlueDiffeo_glueL_inr]; exact glueL_mem_glueSet hf' hg' w
  · rw [glueR_mem_glueSet (hf.sum hf') (hg.sum hg')]
    rcases w with w | w
    · rw [sumGlueDiffeo_glueR_inl]; exact glueR_mem_glueSet hf hg w
    · rw [sumGlueDiffeo_glueR_inr]; exact glueR_mem_glueSet hf' hg' w

/-- The isomorphism behind tensoring a composite with an identity on the left keeps the real
points. -/
theorem keeps_compLeftDiffeo {RW : Set W.as.carrier} (hf : IsRealSet RX RY f Rf)
    (hg : IsRealSet RY RZ g Rg) :
    Keeps (glueSet (sumSet (segmentSet RW) Rf) (sumSet (segmentSet RW) Rg))
      (sumSet (segmentSet RW) (glueSet Rf Rg)) (Class.ofDiffeo (compLeftDiffeo W f g)) := by
  have h : IsRealSet RW RW (cylinder W.as) (segmentSet RW) := isRealSet_segmentSet RW
  rw [compLeftDiffeo, ← Class.vcomp_ofDiffeo, ← Class.sum_ofDiffeo]
  exact (keeps_sumGlueDiffeo h h hf hg).vcomp
    ((keeps_leftUnit h).sum (keeps_ofDiffeo _ fun _ => Iff.rfl))

/-- The isomorphism behind tensoring a composite with an identity on the right keeps the real
points. -/
theorem keeps_compRightDiffeo {RW : Set W.as.carrier} (hf : IsRealSet RX RY f Rf)
    (hg : IsRealSet RY RZ g Rg) :
    Keeps (glueSet (sumSet Rf (segmentSet RW)) (sumSet Rg (segmentSet RW)))
      (sumSet (glueSet Rf Rg) (segmentSet RW)) (Class.ofDiffeo (compRightDiffeo f g W)) := by
  have h : IsRealSet RW RW (cylinder W.as) (segmentSet RW) := isRealSet_segmentSet RW
  rw [compRightDiffeo, ← Class.vcomp_ofDiffeo, ← Class.sum_ofDiffeo]
  exact (keeps_sumGlueDiffeo hf hg h h).vcomp
    ((keeps_ofDiffeo _ fun _ => Iff.rfl).sum (keeps_leftUnit h))

end Sums

end BordismPresentation.Model

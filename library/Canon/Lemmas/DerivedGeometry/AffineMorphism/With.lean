import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Affine morphisms with base changes in a set of maps of algebras

Let `S` be a set of edges of the base that is closed under composition and contains the invertible
edges.  A map of prestacks is affine with base changes in `S` exactly when every left fibration
with a strongly initial vertex pulls back along it to one with such a vertex, reached from the
first by an edge over a map in `S`.  So these maps compose and are stable under base change along
left fibrations.

## Main results

* `DerivedGeometry.homMk_slicePointEdge`: the map carried by a point of an affine.
* `DerivedGeometry.IsAffineMorphismWith.exists_edge_pullback`,
  `DerivedGeometry.isAffineMorphismWith_of_forall`: the criterion.
* `DerivedGeometry.IsAffineMorphismWith.comp`: composition.
* `DerivedGeometry.IsAffineMorphismWith.of_isPullback`: base change along left fibrations.
* `DerivedGeometry.IsAffineMorphismWith.of_isStronglyInitial`: change of model of a point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {B W X Y Z T : SSet.{u}}

/-- The two edges out of the first corner of a square whose bottom edge and first side are
degenerate are homotopic. -/
theorem homMk_eq_of_square [Quasicategory Y] (φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) {y z : Y _⦋0⦌}
    (e e' : Edge y z)
    (h₀ : φ.app _ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge = Y.σ 0 y)
    (h₁ : φ.app _ (squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).edge = Y.σ 0 y)
    (he : φ.app _ (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).edge = e.edge)
    (he' : φ.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge = e'.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have h₀₀ : φ.app _ (InfinityCat.squareVertex 0 0) = y := by
    rw [← (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).src_eq, SSet.δ_naturality_apply, h₀]
    exact (SSet.Edge.id y).src_eq
  have h₁₁ : φ.app _ (InfinityCat.squareVertex 1 1) = z := by
    rw [← (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).tgt_eq, SSet.δ_naturality_apply, he]
    exact e.tgt_eq
  let d : Edge y z := ((squareEdge 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)).map φ).ofEq h₀₀ h₁₁
  have s : SSet.Edge.CompStruct (SSet.Edge.id y) e d := ((squareComp.{u} 1 0).map φ).ofEq h₀ he rfl
  have t : SSet.Edge.CompStruct (SSet.Edge.id y) e' d :=
    ((squareComp.{u} 0 1).map φ).ofEq h₁ he' rfl
  have hid := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) y
  have key : ∀ f : Edge y z, SSet.Edge.CompStruct (SSet.Edge.id y) f d →
      Truncated.HomotopyCategory.homMk f.toTruncated =
        Truncated.HomotopyCategory.homMk d.toTruncated := fun f hf =>
    ((Category.id_comp _).symm.trans (congrArg (fun a => a ≫ _) hid.symm)).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk hf.toTruncated)
  exact (key e s).trans (key e' t).symm

/-- The cocone of the identity of a vertex. -/
abbrev sliceIdentity (y : Y _⦋0⦌) : (altSlice (SSet.const y : Δ[0] ⟶ Y)) _⦋0⦌ :=
  altSlice.coconeVertexOf (p := (SSet.const y : Δ[0] ⟶ Y)) (SSet.const y) y (comp_const _ _)
    (comp_const _ _)

/-- **The map carried by a point of an affine** is the image of the edge to that point from the
identity. -/
theorem homMk_slicePointEdge [Quasicategory Y] {y : Y _⦋0⦌}
    {x : (altSlice (SSet.const y : Δ[0] ⟶ Y)) _⦋0⦌} (e : Edge (sliceIdentity y) x)
    (e' : Edge y ((altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ x))
    (he' : e'.edge = (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ e.edge) :
    Truncated.HomotopyCategory.homMk (slicePointEdge x).toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨⟨⟨G, v⟩, hG₀, hG₁⟩, hs⟩ : ∃ w, w = e.edge := ⟨_, rfl⟩
  let φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ▷ Δ[1] ≫ G
  have hδ : ∀ (i : Fin 2) (s : (altSlice (SSet.const y : Δ[0] ⟶ Y)) _⦋0⦌),
      (altSlice (SSet.const y : Δ[0] ⟶ Y)).δ i e.edge = s →
        ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ i) ▷ Δ[1] ≫ G = s.1.1 := fun i s hi => by
    subst hi
    rw [← hs]
    rfl
  let pt : (Δ[0] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hpt : ∀ a b : (Δ[0] : SSet.{u}) _⦋1⦌, a = b := fun a b =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (Fin.zero_le _)
  have h00 : stdSimplex.edge.{u} 1 0 0 le_rfl = endSimplex _ 0 :=
    SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have h11 : stdSimplex.edge.{u} 1 1 1 le_rfl = endSimplex _ 1 :=
    SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have hφ : ∀ a b : (Δ[1] : SSet.{u}) _⦋1⦌, φ.app _ (a, b) = G.app _ ((pt, a), b) := fun a b =>
    congrArg (G.app _) (Prod.ext (Prod.ext (hpt _ _) rfl) rfl)
  refine homMk_eq_of_square φ _ _ ?_ ?_ ?_ ?_
  · refine (hφ id₁ (stdSimplex.edge 1 0 0 le_rfl)).trans ?_
    rw [h00]
    exact (congrArg (fun g => g.app _ ((pt, id₁) : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌)) hG₀).trans
      (InfinityCat.const_app_edge y _)
  · refine (hφ (stdSimplex.edge 1 0 0 le_rfl) id₁).trans ?_
    refine Eq.trans ?_ ((congrArg (fun g => g.app _ (((pt, pt), id₁) :
      (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1]) _⦋1⦌)) (hδ 1 _ e.src_eq)).trans
        (InfinityCat.const_app_edge y _))
    refine congrArg (G.app _) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  · refine (hφ (stdSimplex.edge 1 1 1 le_rfl) id₁).trans ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
    refine Eq.trans ?_ ((congrArg (fun g => g.app _ (((pt, pt), id₁) :
      (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1]) _⦋1⦌)) (hδ 0 x e.tgt_eq)).trans ?_)
    · refine congrArg (G.app _) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
    · refine congrArg (x.1.1.app _) (Prod.ext (Prod.ext (hpt _ _)
        (hpt _ _)) ?_)
      exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  · rw [he', ← hs]
    refine (hφ id₁ (stdSimplex.edge 1 1 1 le_rfl)).trans ?_
    rw [h11]
    refine (congrArg (fun g => g.app _ ((pt, id₁) : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌)) hG₁).trans ?_
    exact congrArg (v.app _) (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)

variable {S : Set (B _⦋1⦌)}

/-- A set of edges closed under composition and with the invertible edges contains with every
edge the edges homotopic to it. -/
theorem mem_of_homMk_eq [Quasicategory Y] (q : Y ⟶ B)
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S) {a b : Y _⦋0⦌}
    {e e' : Edge a b}
    (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated)
    (he : q.app _ e.edge ∈ S) : q.app _ e'.edge ∈ S := by
  obtain ⟨t⟩ := homotopicL_of_homMk_eq h
  have s := (SSet.Edge.CompStruct.ofTruncated (e₁₂ := SSet.Edge.id b) t).map q
  have := hcomp s.simplex (by rw [s.d₂]; exact he) (by
    rw [s.d₀]
    exact hinv _ ((isInvertibleEdge_id b).map q))
  rwa [s.d₁] at this

section Criterion

variable [Quasicategory B] {q : Y ⟶ B}
  (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
  (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)

/-- A map over `Y` between left fibrations corepresented over the same vertex pulls back to an
equivalence. -/
theorem isStronglyInitial_pullbackMap [Quasicategory Y] [Quasicategory X] {f : X ⟶ Y}
    {τ : W ⟶ Y} {π : T ⟶ Y} (hτ : leftFibrations τ) (hπ : leftFibrations π) {g : W ⟶ T}
    (hg : g ≫ π = τ) {w : W _⦋0⦌} (hw : IsStronglyInitial w)
    (hgw : IsStronglyInitial (g.app _ w)) {c : (pullback τ f : SSet.{u}) _⦋0⦌}
    (hc : IsStronglyInitial c) :
    IsStronglyInitial ((pullback.lift (pullback.fst τ f ≫ g) (pullback.snd τ f)
      (by rw [Category.assoc, hg, pullback.condition]) :
        pullback τ f ⟶ pullback π f).app _ c) := by
  have := hτ.innerFibration
  have := hπ.innerFibration
  refine IsEquivalence.isStronglyInitial_app ?_ hc
  exact (InfinityCat.IsEquivalence.isEquivalenceOver
    (leftFibrations.isEquivalence_of_isStronglyInitial hτ hπ g hg hw hgw)
    (leftFibrations.isCoCartesianFibration hτ) (leftFibrations.isCoCartesianFibration hπ)
    hg).isEquivalence_baseChange
    (IsPullback.of_hasPullback τ f) (IsPullback.of_hasPullback π f) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

include hcomp hinv

/-- **The base changes of an affine map in `S`**: a left fibration corepresented by `s` pulls back
to one corepresented by a vertex that an edge over a map in `S` reaches from `s`. -/
theorem IsAffineMorphismWith.exists_edge_pullback (hq : leftFibrations q) [Quasicategory X]
    {f : X ⟶ Y} (hf : IsAffineMorphismWith q S f) {π : T ⟶ Y} (hπ : leftFibrations π)
    {s : T _⦋0⦌} (hs : IsStronglyInitial s) :
    ∃ (v : (pullback π f : SSet.{u}) _⦋0⦌) (e : Edge s ((pullback.fst π f).app _ v)),
      IsStronglyInitial v ∧ q.app _ (π.app _ e.edge) ∈ S := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  obtain ⟨c, hc, hS⟩ := hf.exists_initial (π.app _ s)
  let τ := altSlice.forget (SSet.const (π.app _ s) : Δ[0] ⟶ Y)
  have hi := HomInitial.isStronglyInitial_identity (π.app _ s)
  obtain ⟨g, hg, hgs⟩ := leftFibrations.exists_map_of_isStronglyInitial hπ τ hi s
    (SSet.yonedaEquiv_const _).symm
  let i := (isPullback_fibreProduct f τ).flip.isoPullback
  let x : (altSlice (SSet.const (π.app _ s) : Δ[0] ⟶ Y)) _⦋0⦌ :=
    (pullback.fst τ f).app _ (i.hom.app _ c)
  have hx : x = c.1.2 := by
    rw [show x = (i.hom ≫ pullback.fst τ f).app _ c from rfl, IsPullback.isoPullback_hom_fst]
    rfl
  obtain ⟨σ⟩ := hi.nonempty_edge x
  have hv := isStronglyInitial_pullbackMap (altSlice.leftFibrations_forget _) hπ hg hi
    (hgs.symm ▸ hs) ((isStronglyInitial_app_iff_of_isIso i.hom c).2 hc)
  let k : pullback τ f ⟶ pullback π f := pullback.lift (pullback.fst τ f ≫ g) (pullback.snd τ f)
    (by rw [Category.assoc, hg, pullback.condition])
  have hk : (pullback.fst π f).app _ (k.app _ (i.hom.app _ c)) = g.app _ x := by
    rw [show (pullback.fst π f).app _ (k.app _ (i.hom.app _ c)) =
      (k ≫ pullback.fst π f).app _ (i.hom.app _ c) from rfl, pullback.lift_fst]
    rfl
  refine ⟨k.app _ (i.hom.app _ c), (σ.map g).ofEq hgs hk.symm, hv, ?_⟩
  have he : π.app _ ((σ.map g).ofEq hgs hk.symm).edge = τ.app _ σ.edge :=
    congrArg (fun φ => φ.app _ σ.edge) hg
  rw [he]
  refine mem_of_homMk_eq q hcomp hinv (homMk_slicePointEdge σ
    ((σ.map τ).ofEq (SSet.yonedaEquiv_const _) rfl) rfl) ?_
  rw [hx]
  exact hS

/-- **The criterion**: a map of prestacks is affine with base changes in `S` if every vertex is
the image of a strongly initial vertex of a left fibration whose pullback has a strongly initial
vertex reached by an edge over a map in `S`. -/
theorem isAffineMorphismWith_of_forall (hq : leftFibrations q) [Quasicategory X] {f : X ⟶ Y}
    (hfq : leftFibrations (f ≫ q))
    (h : ∀ y : Y _⦋0⦌, ∃ (T : SSet.{u}) (π : T ⟶ Y) (s : T _⦋0⦌)
      (v : (pullback π f : SSet.{u}) _⦋0⦌) (e : Edge s ((pullback.fst π f).app _ v)),
        leftFibrations π ∧ IsStronglyInitial s ∧ π.app _ s = y ∧ IsStronglyInitial v ∧
          q.app _ (π.app _ e.edge) ∈ S) :
    IsAffineMorphismWith q S f := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  refine ⟨inferInstance, hq, hfq, fun y => ?_⟩
  obtain ⟨T, π, s, v, e, hπ, hs, rfl, hv, hS⟩ := h y
  let τ := altSlice.forget (SSet.const (π.app _ s) : Δ[0] ⟶ Y)
  have hi := HomInitial.isStronglyInitial_identity (π.app _ s)
  obtain ⟨g, hg, hgs⟩ := leftFibrations.exists_map_of_isStronglyInitial
    (altSlice.leftFibrations_forget (SSet.const (π.app _ s) : Δ[0] ⟶ Y)) π hs
    (sliceIdentity (π.app _ s)) (SSet.yonedaEquiv_const _)
  let i := (isPullback_fibreProduct f τ).flip.isoPullback
  let k : pullback π f ⟶ pullback τ f := pullback.lift (pullback.fst π f ≫ g) (pullback.snd π f)
    (by rw [Category.assoc, hg, pullback.condition])
  let c : (pointFibreProduct f (π.app _ s) : SSet.{u}) _⦋0⦌ := i.inv.app _ (k.app _ v)
  have hc : c.1.2 = g.app _ ((pullback.fst π f).app _ v) := by
    rw [show c.1.2 = (i.inv ≫ (fibreProduct f τ).ι ≫ snd _ _).app _ (k.app _ v) from rfl,
      IsPullback.isoPullback_inv_fst,
      show (pullback.fst τ f).app _ (k.app _ v) = (k ≫ pullback.fst τ f).app _ v from rfl,
      pullback.lift_fst]
    rfl
  refine ⟨c, (isStronglyInitial_app_iff_of_isIso i.inv _).2
    (isStronglyInitial_pullbackMap hπ (altSlice.leftFibrations_forget _) hg hs
      (hgs.symm ▸ hi) hv), ?_⟩
  let σ : Edge (sliceIdentity (π.app _ s)) c.1.2 := (e.map g).ofEq hgs hc.symm
  refine mem_of_homMk_eq q hcomp hinv (homMk_slicePointEdge σ
    ((σ.map τ).ofEq (SSet.yonedaEquiv_const _) rfl) rfl).symm ?_
  rw [show ((σ.map τ).ofEq (SSet.yonedaEquiv_const _) rfl).edge = π.app _ e.edge from
    congrArg (fun φ => φ.app _ e.edge) hg]
  exact hS

/-- **Composites** of affine maps with base changes in `S` have base changes in `S`. -/
theorem IsAffineMorphismWith.comp {p : Z ⟶ B} (hp : leftFibrations p) (hq : leftFibrations q)
    [Quasicategory X] {f : X ⟶ Y} {g : Y ⟶ Z} (hgp : g ≫ p = q)
    (hf : IsAffineMorphismWith q S f) (hg : IsAffineMorphismWith p S g) :
    IsAffineMorphismWith p S (f ≫ g) := by
  have := hp.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration p
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have hfg : leftFibrations ((f ≫ g) ≫ p) := by
    rw [Category.assoc, hgp]
    exact hf.leftFibrations_source
  refine isAffineMorphismWith_of_forall hcomp hinv hp hfg fun z => ?_
  have hτ := altSlice.leftFibrations_forget (SSet.const z : Δ[0] ⟶ Z)
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z)
  have hs := HomInitial.isStronglyInitial_identity z
  obtain ⟨v, e, hv, he⟩ := hg.exists_edge_pullback hcomp hinv hp hτ hs
  have hsnd : leftFibrations (pullback.snd τ g) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) τ g hτ
  obtain ⟨w, e', hw, he'⟩ := hf.exists_edge_pullback hcomp hinv hq hsnd hv
  let i := pullbackLeftPullbackSndIso τ g f
  have := hτ.innerFibration
  have : Quasicategory (altSlice (SSet.const z : Δ[0] ⟶ Z)) :=
    quasicategory_of_innerFibration τ
  let e'' := e'.map (pullback.fst τ g)
  have := quasicategory₂_truncation (E := altSlice (SSet.const z : Δ[0] ⟶ Z))
  let r := SSet.Edge.ofTruncated (Truncated.Edge.comp
    (A := (truncation 2).obj (altSlice (SSet.const z : Δ[0] ⟶ Z))) e.toTruncated e''.toTruncated)
  let t : SSet.Edge.CompStruct e e'' r :=
    SSet.Edge.CompStruct.ofTruncated (Truncated.Edge.compStruct
      (A := (truncation 2).obj (altSlice (SSet.const z : Δ[0] ⟶ Z))) e.toTruncated e''.toTruncated)
  have hi : (pullback.fst τ (f ≫ g)).app _ (i.hom.app _ w) =
      (pullback.fst τ g).app _ ((pullback.fst (pullback.snd τ g) f).app _ w) := by
    rw [show (pullback.fst τ (f ≫ g)).app _ (i.hom.app _ w) =
      (i.hom ≫ pullback.fst τ (f ≫ g)).app _ w from rfl, pullbackLeftPullbackSndIso_hom_fst]
    rfl
  refine ⟨_, τ, sliceIdentity z, i.hom.app _ w, r.ofEq rfl hi.symm, hτ, hs,
    SSet.yonedaEquiv_const _, (isStronglyInitial_app_iff_of_isIso i.hom w).2 hw, ?_⟩
  let t' := (t.map τ).map p
  have h := hcomp t'.simplex (by rw [t'.d₂]; exact he) (by
    rw [t'.d₀]
    refine (congrArg (· ∈ S) ?_).mp he'
    rw [← hgp]
    exact congrArg (p.app _)
      (congrArg (fun φ => φ.app _ e'.edge) (pullback.condition (f := τ) (g := g))).symm)
  rw [t'.d₁] at h
  exact h

/-- **Base change along a left fibration** keeps affine maps with base changes in `S`. -/
theorem IsAffineMorphismWith.of_isPullback {p : Z ⟶ B} (hq : leftFibrations q)
    [Quasicategory X] [Quasicategory W] {l' : W ⟶ X} {f' : W ⟶ Z} {f : X ⟶ Y} {l : Z ⟶ Y}
    (hlp : l ≫ q = p) (hf : IsAffineMorphismWith q S f) (h : IsPullback l' f' f l)
    (hl : leftFibrations l) : IsAffineMorphismWith p S f' := by
  subst hlp
  have hp : leftFibrations (l ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hl hq
  have := hp.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration (l ≫ q)
  have hl' : leftFibrations l' :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) h.flip hl
  have hfp : leftFibrations (f' ≫ l ≫ q) := by
    rw [← Category.assoc, ← h.w, Category.assoc]
    exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hl' hf.leftFibrations_source
  refine isAffineMorphismWith_of_forall hcomp hinv hp hfp fun z => ?_
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hτl : leftFibrations (τ ≫ l) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hl
  have hs := HomInitial.isStronglyInitial_identity z
  obtain ⟨v, e, hv, he⟩ := hf.exists_edge_pullback hcomp hinv hq hτl hs
  let i := ((IsPullback.of_hasPullback τ f').flip.paste_horiz h).flip.isoPullback
  have hi : (pullback.fst τ f').app _ (i.inv.app _ v) = (pullback.fst (τ ≫ l) f).app _ v := by
    rw [show (pullback.fst τ f').app _ (i.inv.app _ v) =
      (i.inv ≫ pullback.fst τ f').app _ v from rfl, IsPullback.isoPullback_inv_fst]
  exact ⟨_, τ, sliceIdentity z, i.inv.app _ v, e.ofEq rfl hi.symm, hτ, hs,
    SSet.yonedaEquiv_const _, (isStronglyInitial_app_iff_of_isIso i.inv v).2 hv, he⟩

/-- **Change of model**: left fibrations over a prestack corepresented over the same point have
base changes in `S` together. -/
theorem IsAffineMorphismWith.of_isStronglyInitial (hq : leftFibrations q) {f : W ⟶ Y} {f' : T ⟶ Y}
    (hf : IsAffineMorphismWith q S f) (hfl : leftFibrations f) (hfl' : leftFibrations f')
    {c : W _⦋0⦌} {c' : T _⦋0⦌} (hc : IsStronglyInitial c) (hc' : IsStronglyInitial c')
    (h : f'.app _ c' = f.app _ c) : IsAffineMorphismWith q S f' := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have := hfl.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration f
  have := hfl'.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration f'
  obtain ⟨g, hg, hgc⟩ := leftFibrations.exists_map_of_isStronglyInitial hfl' f hc c' h
  have hfq : leftFibrations (f' ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hfl' hq
  refine isAffineMorphismWith_of_forall hcomp hinv hq hfq fun y => ?_
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have := hτ.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ Y)) := quasicategory_of_innerFibration τ
  have hs := HomInitial.isStronglyInitial_identity y
  obtain ⟨v, e, hv, he⟩ := hf.exists_edge_pullback hcomp hinv hq hτ hs
  let k : pullback f τ ⟶ pullback f' τ := pullback.lift (pullback.fst f τ ≫ g) (pullback.snd f τ)
    (by rw [Category.assoc, hg, pullback.condition])
  have hk := isStronglyInitial_pullbackMap hfl hfl' hg hc (hgc.symm ▸ hc')
    ((isStronglyInitial_app_iff_of_isIso (pullbackSymmetry τ f).hom v).2 hv)
  let v' := (pullbackSymmetry f' τ).hom.app _ (k.app _ ((pullbackSymmetry τ f).hom.app _ v))
  have hv' : (pullback.fst τ f').app _ v' = (pullback.fst τ f).app _ v := by
    rw [show (pullback.fst τ f').app _ v' = ((pullbackSymmetry τ f).hom ≫ k ≫
      (pullbackSymmetry f' τ).hom ≫ pullback.fst τ f').app _ v from rfl,
      pullbackSymmetry_hom_comp_fst, pullback.lift_snd, pullbackSymmetry_hom_comp_snd]
  exact ⟨_, τ, sliceIdentity y, v', e.ofEq rfl hv'.symm, hτ, hs, SSet.yonedaEquiv_const _,
    (isStronglyInitial_app_iff_of_isIso (pullbackSymmetry f' τ).hom _).2 hk, he⟩

end Criterion

end DerivedGeometry

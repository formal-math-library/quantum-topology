import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SlicePushout
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent

/-!
# The diagonal at an affine open is a pushout along the multiplication

Let `q : X ⟶ S` be a left fibration, `ψ : K ⟶ X ×_S X` a trivial fibration, `D : X ⟶ K` a lift
of the diagonal and `ρ : Z ⟶ K` a left fibration replacing `D`.  Let `U ⟶ X` be a monomorphic
left fibration whose total space has a strongly initial vertex over `a`, and let `c` be a
coproduct of `a` with itself.  Then an edge `μ : c ⟶ a` restricts to the identity on both copies
of `a`, and the end of an initial vertex of `ρ` over the slice under the image of the initial
vertex is the corner of a pushout of `μ` along itself.  The edge `μ` lies below an edge out of a
vertex `m` of `K` over the coproduct, which is initial among the pairs of points of `U`.

## Main results

* `DerivedGeometry.exists_diagonal_pair`: the initial pair and its edge to the diagonal.
* `DerivedGeometry.exists_diagonal_pushout`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {S U X K Z : SSet.{u}}

/-- A trivial fibration is surjective on vertices. -/
theorem exists_app_eq_of_trivialFibrations {p : X ⟶ S} (hp : SSet.trivialFibrations p)
    (b : S _⦋0⦌) : ∃ a : X _⦋0⦌, p.app _ a = b := by
  have := hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let top : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
    { app := fun m => TypeCat.ofHom fun t => t.2.elim
      naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun t => t.2.elim }
  have sq : CommSq top (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p (SSet.yonedaEquiv.symm b) :=
    ⟨SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => t.2.elim⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- An edge of a slice from the identity gives the class of the arrow of its end. -/
theorem homMk_slicePointEdge_of_edge {T : SSet.{u}} [Quasicategory K] {z : K _⦋0⦌}
    (g : T ⟶ altSlice (SSet.const z : Δ[0] ⟶ K)) {t n : T _⦋0⦌}
    (ht : g.app _ t = sliceIdentity z) (e : Edge t n) {r : K _⦋0⦌}
    (hr : (altSlice.forget (SSet.const z : Δ[0] ⟶ K)).app _ (g.app _ n) = r)
    (σ σ' : Edge z r) (hσ : σ.edge = (slicePointEdge (g.app _ n)).edge)
    (hσ' : σ'.edge = (altSlice.forget (SSet.const z : Δ[0] ⟶ K)).app _ (g.app _ e.edge)) :
    homMk σ.toTruncated = homMk σ'.toTruncated := by
  subst hr
  obtain rfl : σ = slicePointEdge (g.app _ n) := SSet.Edge.ext hσ
  exact homMk_slicePointEdge ((e.map g).ofEq ht rfl) σ' hσ'

/-- Homotopic edges have homotopic images. -/
theorem homMk_map_ofEq [Quasicategory S] [Quasicategory K] (F : K ⟶ S) {x y : K _⦋0⦌}
    {e e' : Edge x y} (h : homMk e.toTruncated = homMk e'.toTruncated) {a b : S _⦋0⦌}
    (hx : F.app _ x = a) (hy : F.app _ y = b) :
    homMk ((e.map F).ofEq hx hy).toTruncated = homMk ((e'.map F).ofEq hx hy).toTruncated := by
  subst hx hy
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2
    (((congrArg (homMk e.toTruncated ≫ ·)
      (SSet.Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj K) y)).trans
        (Category.comp_id _)).trans h)
  have hid : (Edge.id y).map F = Edge.id (F.app _ y) :=
    SSet.Edge.ext (σ_naturality_apply F 0 y)
  have := (TwoCells.nonempty_compStruct_iff (e.map F) ((Edge.id y).map F) (e'.map F)).1
    ⟨t.map F⟩
  rw [hid] at this
  exact ((Category.comp_id _).symm.trans (congrArg (homMk (e.map F).toTruncated ≫ ·)
    (SSet.Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj S) _).symm)).trans this

/-- In the part of a simplicial set cut out by a monomorphic left fibration every composable pair
of edges out of the image of a strongly initial vertex composes to every edge with the same ends. -/
theorem nonempty_compStruct_of_open {j : U ⟶ X} [Mono j] (hj : leftFibrations j) {o : U _⦋0⦌}
    (ho : IsStronglyInitial o) {x x' : X _⦋0⦌} (a : Edge (j.app _ o) x) (b : Edge x x')
    (c : Edge (j.app _ o) x') : Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨y, a', hy, ha⟩ := hj.exists_edge_lift o a
  obtain ⟨y', b', hy', hb⟩ := hj.exists_edge_lift y (b.ofEq hy.symm rfl)
  obtain ⟨y'', c', hy'', hc⟩ := hj.exists_edge_lift o c
  obtain rfl : y'' = y' :=
    (CategoryTheory.injective_of_mono (j.app (op ⦋0⦌))) (hy''.trans hy'.symm)
  obtain ⟨t⟩ := ho.nonempty_compStruct a' b' c'
  subst hy hy'
  obtain rfl : a'.map j = a := SSet.Edge.ext ha
  obtain rfl : b'.map j = b := SSet.Edge.ext hb
  obtain rfl : c'.map j = c := SSet.Edge.ext hc
  exact ⟨t.map j⟩

/-- **The pair of two copies of an affine open** and its edge to the diagonal: a vertex `m` of
`K` over the coproduct, initial among the pairs of points of the open, with an edge to the image
of the diagonal lying over the identity on both copies, and at it a strongly initial vertex of
the slice of the replacement. -/
theorem exists_diagonal_pair [Quasicategory S] {q : X ⟶ S} (hq : leftFibrations q)
    {j : U ⟶ X} [Mono j] (hj : leftFibrations j) {o : U _⦋0⦌} (ho : IsStronglyInitial o)
    {a c : S _⦋0⦌} (hoa : q.app _ (j.app _ o) = a) (l₁ l₂ : Edge a c)
    {w₀ : (pullback (altSlice.forget (SSet.const a : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))) _⦋0⦌} (hw₀ : IsStronglyInitial w₀)
    (hw₁ : (pullback.fst (altSlice.forget (SSet.const a : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))).app _ w₀ = altSlice.edgeVertex a l₁)
    (hw₂ : (pullback.snd (altSlice.forget (SSet.const a : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))).app _ w₀ = altSlice.edgeVertex a l₂)
    {ψ : K ⟶ pullback q q} (hψ : SSet.trivialFibrations ψ) {D : X ⟶ K}
    (hD : D ≫ ψ = pullback.diagonal q) {i : X ⟶ Z} (hi : InfinityCat.IsEquivalence i)
    {ρ : Z ⟶ K} (hρ : leftFibrations ρ) (hiρ : i ≫ ρ = D) :
    ∃ (m : K _⦋0⦌) (σ : Edge m (D.app _ (j.app _ o)))
      (hm : (ψ ≫ pullback.fst q q ≫ q).app _ m = c)
      (hv : (ψ ≫ pullback.fst q q ≫ q).app _ (D.app _ (j.app _ o)) = a),
      (Nonempty (Edge.CompStruct l₁ ((σ.map (ψ ≫ pullback.fst q q ≫ q)).ofEq hm hv) (Edge.id a)) ∧
        Nonempty
          (Edge.CompStruct l₂ ((σ.map (ψ ≫ pullback.fst q q ≫ q)).ofEq hm hv) (Edge.id a))) ∧
      (∃ (x : Edge (j.app _ o) ((ψ ≫ pullback.fst q q).app _ m))
        (h : q.app _ ((ψ ≫ pullback.fst q q).app _ m) = c),
        homMk ((x.map q).ofEq hoa h).toTruncated = homMk l₁.toTruncated) ∧
      (∃ (x : Edge (j.app _ o) ((ψ ≫ pullback.snd q q).app _ m))
        (h : q.app _ ((ψ ≫ pullback.snd q q).app _ m) = c),
        homMk ((x.map q).ofEq hoa h).toTruncated = homMk l₂.toTruncated) ∧
      (∀ x : K _⦋0⦌, Nonempty (Edge (j.app _ o) ((ψ ≫ pullback.fst q q).app _ x)) →
        Nonempty (Edge (j.app _ o) ((ψ ≫ pullback.snd q q).app _ x)) → Nonempty (Edge m x)) ∧
      (∀ (x x' : K _⦋0⦌) (e : Edge m x) (e' : Edge x x') (e'' : Edge m x'),
        Nonempty (Edge.CompStruct e e' e'')) ∧
      ∃ cw : (pullback ρ (altSlice.forget (SSet.const m : Δ[0] ⟶ K))) _⦋0⦌,
        IsStronglyInitial cw ∧
        (pullback.fst ρ (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).app _ cw =
          i.app _ (j.app _ o) ∧
        (slicePointEdge ((pullback.snd ρ
          (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).app _ cw)).edge = σ.edge := by
  let qU := j ≫ q
  have hqU : leftFibrations qU := MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hj hq
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations hqU
  -- the pairs of points of the open and their initial vertex
  let σa := altSlice.forget (SSet.const a : Δ[0] ⟶ S)
  have hσa : leftFibrations σa := altSlice.leftFibrations_forget _
  have hid : IsStronglyInitial (sliceIdentity a) := HomInitial.isStronglyInitial_identity a
  obtain ⟨g, hg, hgo⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hqU σa hid o
    (hoa.trans (SSet.yonedaEquiv_const a).symm)
  have hge : InfinityCat.IsEquivalence g :=
    SSet.leftFibrations.isEquivalence_of_isStronglyInitial hσa hqU g hg hid (hgo ▸ ho)
  let G : pullback σa σa ⟶ pullback qU qU :=
    pullback.map σa σa qU qU g g (𝟙 S) (by simp [hg]) (by simp [hg])
  have hG : InfinityCat.IsEquivalence G := isEquivalence_pullback_map hqU hσa hg hge hg hge
  let jj : pullback qU qU ⟶ pullback q q :=
    pullback.map qU qU q q j j (𝟙 S) (by simp [qU]) (by simp [qU])
  have hjj₁ : jj ≫ pullback.fst q q = pullback.fst qU qU ≫ j := pullback.lift_fst _ _ _
  have hjj₂ : jj ≫ pullback.snd q q = pullback.snd qU qU ≫ j := pullback.lift_snd _ _ _
  have : Mono jj := ⟨fun g₁ g₂ h => by
    refine pullback.hom_ext ((cancel_mono j).1 ?_) ((cancel_mono j).1 ?_)
    · simpa [hjj₁, hjj₂] using congrArg (· ≫ pullback.fst q q) h
    · simpa [hjj₁, hjj₂] using congrArg (· ≫ pullback.snd q q) h⟩
  have hjj : leftFibrations jj :=
    MorphismProperty.pullbackMap (P := leftHornInclusions.{u}.rlp) (f := qU) (g := qU)
      (f' := q) (g' := q) hj hj rfl rfl
  -- their preimage in `K` and its initial vertex
  let ι := pullback.fst ψ jj
  have hι : leftFibrations ι :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) ψ jj hjj
  have hsnd : SSet.trivialFibrations (pullback.snd ψ jj) :=
    trivialFibrations_of_isPullback (IsPullback.of_hasPullback _ _) hψ
  obtain ⟨m', hm'⟩ := exists_app_eq_of_trivialFibrations hsnd (G.app _ w₀)
  have hm'i : IsStronglyInitial m' :=
    (isStronglyInitial_app_iff_of_trivialFibration hsnd m').1 (hm' ▸ hG.isStronglyInitial_app hw₀)
  have hK : leftFibrations (ψ ≫ pullback.fst q q ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_of_trivialFibrations hψ) (leftFibrations_diagonalObj hq)
  have := quasicategory_of_leftFibrations hK
  have := quasicategory_of_leftFibrations hι
  -- the diagonal meets the preimage in the open
  let u₀ : U ⟶ pullback ι D := pullback.lift
    (pullback.lift (j ≫ D) (pullback.diagonal qU) (by
      rw [Category.assoc, hD]
      apply pullback.hom_ext <;>
        simp [hjj₁, hjj₂, pullback.diagonal_fst_assoc, pullback.diagonal_snd_assoc]))
    j (pullback.lift_fst _ _ _)
  have : Mono (pullback.snd ι D) := inferInstance
  have hret : pullback.fst ι D ≫ pullback.snd ψ jj ≫ pullback.fst qU qU ≫ j =
      pullback.snd ι D := by
    have h := congrArg (· ≫ ψ ≫ pullback.fst q q) (pullback.condition (f := ι) (g := D))
    simp only [Category.assoc, reassoc_of% hD, pullback.diagonal_fst, ι,
      pullback.condition_assoc, hjj₁, Category.comp_id] at h
    exact h
  have : IsIso u₀ := ⟨pullback.fst ι D ≫ pullback.snd ψ jj ≫ pullback.fst qU qU,
    by erw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst], by
      refine (cancel_mono (pullback.snd ι D)).1 ?_
      rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      simpa only [Category.assoc] using hret⟩
  let v₀ := pullback.map ι D ι ρ (𝟙 _) i (𝟙 K) (by simp) (by simp [hiρ])
  have hv₀ : InfinityCat.IsEquivalence v₀ := isEquivalence_pullback_map_snd hι hiρ hi
  have hu : IsStronglyInitial (v₀.app _ (u₀.app _ o)) :=
    hv₀.isStronglyInitial_app ((isStronglyInitial_app_iff_of_isIso u₀ o).2 ho)
  -- the same over the slice under the initial vertex of the preimage
  let m := ι.app _ m'
  let σm := altSlice.forget (SSet.const m : Δ[0] ⟶ K)
  have hσm : leftFibrations σm := altSlice.leftFibrations_forget _
  obtain ⟨g', hg', hgm⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hσm ι hm'i
    (sliceIdentity m) (SSet.yonedaEquiv_const m)
  have hge' : InfinityCat.IsEquivalence g' := SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    hι hσm g' hg' hm'i (hgm ▸ HomInitial.isStronglyInitial_identity m)
  let cw : (pullback ρ σm) _⦋0⦌ := (pullbackSymmetry σm ρ).hom.app _
    ((pullback.map ι ρ σm ρ g' (𝟙 Z) (𝟙 K) (by simp [hg']) (by simp)).app _
      (v₀.app _ (u₀.app _ o)))
  have hcw : IsStronglyInitial cw := (isStronglyInitial_app_iff_of_isIso _ _).2
    ((isEquivalence_pullback_map_fst hρ hg' hge').isStronglyInitial_app hu)
  let n : (pullback ψ jj) _⦋0⦌ :=
    (pullback.lift (j ≫ D) (pullback.diagonal qU) (by
      rw [Category.assoc, hD]
      apply pullback.hom_ext <;>
        simp [hjj₁, hjj₂, pullback.diagonal_fst_assoc, pullback.diagonal_snd_assoc]) :
          U ⟶ pullback ψ jj).app _ o
  have hn₁ : ι.app _ n = D.app _ (j.app _ o) := congrArg
    (fun φ : U ⟶ K => φ.app _ o) (pullback.lift_fst (f := ψ) (g := jj) _ _ _)
  have hn₂ : ∀ p : pullback qU qU ⟶ U, pullback.diagonal qU ≫ p = 𝟙 U →
      (pullback.snd ψ jj ≫ p).app _ n = o := fun p hp => by
    refine (congrArg (p.app _) (congrArg (fun φ : U ⟶ pullback qU qU => φ.app _ o)
      (pullback.lift_snd (f := ψ) (g := jj) _ _ _))).trans ?_
    exact congrArg (fun φ : U ⟶ U => φ.app _ o) hp
  have hcs : (pullback.snd ρ σm).app _ cw = g'.app _ n := by
    have e : u₀ ≫ v₀ ≫ pullback.map ι ρ σm ρ g' (𝟙 Z) (𝟙 K) (by simp [hg']) (by simp) ≫
        (pullbackSymmetry σm ρ).hom ≫ pullback.snd ρ σm =
          (u₀ ≫ pullback.fst ι D) ≫ g' := by
      have e₁ : v₀ ≫ pullback.fst ι ρ = pullback.fst ι D :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      rw [pullbackSymmetry_hom_comp_snd, pullback.lift_fst, ← Category.assoc v₀, e₁,
        Category.assoc]
    exact (congrArg (fun φ : U ⟶ altSlice (SSet.const m : Δ[0] ⟶ K) => φ.app _ o) e).trans
      (congrArg (fun φ : U ⟶ pullback ψ jj => g'.app _ (φ.app _ o)) (pullback.lift_fst _ _ _))
  have hz : σm.app _ (g'.app _ n) = D.app _ (j.app _ o) :=
    (congrArg (fun φ : (pullback ψ jj : SSet.{u}) ⟶ K => φ.app _ n) hg').trans hn₁
  let σ : Edge m (D.app _ (j.app _ o)) :=
    (slicePointEdge (g'.app _ n)).ofEq rfl hz
  obtain ⟨en⟩ := hm'i.nonempty_edge n
  let σ' : Edge m (D.app _ (j.app _ o)) := (en.map ι).ofEq rfl hn₁
  have hσσ' : homMk σ.toTruncated = homMk σ'.toTruncated :=
    homMk_slicePointEdge_of_edge g' hgm en hz σ σ' rfl
      (congrArg (fun φ : (pullback ψ jj : SSet.{u}) ⟶ K => φ.app _ en.edge) hg').symm
  -- the two restrictions of the arrow
  let v := ψ ≫ pullback.fst q q ≫ q
  have hvz : v.app _ (D.app _ (j.app _ o)) = a :=
    (congrArg (fun φ : X ⟶ pullback q q => (pullback.fst q q ≫ q).app _ (φ.app _ (j.app _ o)))
      hD).trans ((congrArg (fun φ : X ⟶ S => φ.app _ (j.app _ o))
        (pullback.diagonal_fst_assoc q q)).trans hoa)
  have hvm : v.app _ m = c := by
    have e : ι ≫ v = pullback.snd ψ jj ≫ pullback.fst qU qU ≫ qU := by
      simp [v, ι, pullback.condition_assoc, reassoc_of% hjj₁, qU]
    refine (congrArg (fun φ : (pullback ψ jj : SSet.{u}) ⟶ S => φ.app _ m') e).trans ?_
    refine (congrArg (fun x => (pullback.fst qU qU ≫ qU).app _ x) hm').trans ?_
    refine (congrArg (fun φ : pullback σa σa ⟶ S => φ.app _ w₀)
      (show G ≫ pullback.fst qU qU ≫ qU = pullback.fst σa σa ≫ σa by
        rw [← Category.assoc, show G ≫ pullback.fst qU qU = pullback.fst σa σa ≫ g from
          pullback.lift_fst _ _ _, Category.assoc, hg])).trans ?_
    exact (congrArg (σa.app _) hw₁).trans (SSet.yonedaEquiv_const c)
  -- the two restrictions of the arrow
  have hleg : ∀ (p : pullback qU qU ⟶ U) (pa : pullback σa σa ⟶ altSlice (SSet.const a : Δ[0] ⟶ S)),
      p ≫ qU = pullback.fst qU qU ≫ qU → pullback.diagonal qU ≫ p = 𝟙 U →
      G ≫ p = pa ≫ g → ∀ (l : Edge a c), pa.app _ w₀ = altSlice.edgeVertex a l →
        Nonempty (Edge.CompStruct l ((σ.map v).ofEq hvm hvz) (Edge.id a)) := by
    intro p pa hpq hpd hGp l hl
    obtain ⟨el⟩ := hid.nonempty_edge (altSlice.edgeVertex a l)
    let x₁ : Edge o (p.app _ (G.app _ w₀)) := (el.map g).ofEq hgo
      ((congrArg (g.app _) hl.symm).trans
        (congrArg (fun φ : pullback σa σa ⟶ U => φ.app _ w₀) hGp.symm))
    let x₂ : Edge (p.app _ (G.app _ w₀)) o :=
      (en.map (pullback.snd ψ jj ≫ p)).ofEq (congrArg (p.app _) hm') (hn₂ p hpd)
    obtain ⟨t⟩ := ho.nonempty_compStruct x₁ x₂ (Edge.id o)
    have hv : v.app _ σ'.edge = qU.app _ (p.app _ ((pullback.snd ψ jj).app _ en.edge)) := by
      have e : ι ≫ v = pullback.snd ψ jj ≫ p ≫ qU := by
        simp [v, ι, pullback.condition_assoc, reassoc_of% hjj₁, hpq, qU]
      exact congrArg (fun φ : (pullback ψ jj : SSet.{u}) ⟶ S => φ.app _ en.edge) e
    have hc : qU.app _ (p.app _ (G.app _ w₀)) = c := by
      refine (congrArg (fun φ : pullback σa σa ⟶ S => φ.app _ w₀)
        (show G ≫ p ≫ qU = pa ≫ σa by rw [reassoc_of% hGp, hg])).trans ?_
      exact (congrArg (σa.app _) hl).trans (SSet.yonedaEquiv_const c)
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
    have h := (TwoCells.nonempty_compStruct_iff ((x₁.map qU).ofEq hoa hc)
      ((x₂.map qU).ofEq hc hoa) ((Edge.id o).map qU |>.ofEq hoa hoa)).1
      ⟨(t.map qU).ofEq rfl rfl rfl⟩
    have e₁ : homMk ((x₁.map qU).ofEq hoa hc).toTruncated = homMk l.toTruncated :=
      (homMk_slicePointEdge_of_edge (𝟙 _) rfl el (SSet.yonedaEquiv_const c) l
        ((x₁.map qU).ofEq hoa hc) (slicePointEdge_edgeVertex l).symm
        (congrArg (fun φ : altSlice (SSet.const a : Δ[0] ⟶ S) ⟶ S => φ.app _ el.edge) hg)).symm
    have e₂ : homMk ((σ.map v).ofEq hvm hvz).toTruncated =
        homMk ((x₂.map qU).ofEq hc hoa).toTruncated :=
      (homMk_map_ofEq v hσσ' hvm hvz).trans
        (congrArg (fun e : Edge c a => homMk e.toTruncated) (SSet.Edge.ext hv))
    have e₃ : ((Edge.id o).map qU).ofEq hoa hoa = Edge.id a := by
      subst hoa
      refine SSet.Edge.ext ?_
      exact σ_naturality_apply qU 0 o
    rw [e₁, ← e₂, e₃] at h
    exact h
  have hx : ∀ (p : pullback q q ⟶ X) (pU : pullback qU qU ⟶ U), jj ≫ p = pU ≫ j →
      (pullback.snd ψ jj ≫ pU ≫ j).app _ m' = (ψ ≫ p).app _ m := fun p pU e => by
    exact congrArg (fun φ : (pullback ψ jj : SSet.{u}) ⟶ X => φ.app _ m')
      (show pullback.snd ψ jj ≫ pU ≫ j = ι ≫ ψ ≫ p by rw [← e, ← pullback.condition_assoc])
  have hxe : ∀ (p : pullback qU qU ⟶ U) (p' : pullback q q ⟶ X)
      (pa : pullback σa σa ⟶ altSlice (SSet.const a : Δ[0] ⟶ S)),
      jj ≫ p' = p ≫ j → G ≫ p = pa ≫ g → ∀ (l : Edge a c),
      pa.app _ w₀ = altSlice.edgeVertex a l →
      ∃ (x : Edge (j.app _ o) ((ψ ≫ p').app _ m)) (h : q.app _ ((ψ ≫ p').app _ m) = c),
        homMk ((x.map q).ofEq hoa h).toTruncated = homMk l.toTruncated := by
    intro p p' pa hp hGp l hl
    obtain ⟨el⟩ := hid.nonempty_edge (altSlice.edgeVertex a l)
    have he : (g ≫ j).app _ (altSlice.edgeVertex a l) = (ψ ≫ p').app _ m := by
      rw [← hx p' p hp]
      refine (congrArg ((g ≫ j).app _) hl.symm).trans ?_
      refine (congrArg (fun φ : pullback σa σa ⟶ X => φ.app _ w₀)
        (show pa ≫ g ≫ j = G ≫ p ≫ j by rw [reassoc_of% hGp])).trans ?_
      exact (congrArg (fun x => (p ≫ j).app _ x) hm').symm
    have hc : q.app _ ((ψ ≫ p').app _ m) = c := by
      rw [← he]
      exact (congrArg (fun φ : altSlice (SSet.const a : Δ[0] ⟶ S) ⟶ S =>
        φ.app _ (altSlice.edgeVertex a l)) hg).trans (SSet.yonedaEquiv_const c)
    let x : Edge (j.app _ o) ((ψ ≫ p').app _ m) :=
      (el.map (g ≫ j)).ofEq (congrArg (j.app _) hgo) he
    refine ⟨x, hc, ?_⟩
    exact (homMk_slicePointEdge_of_edge (𝟙 _) rfl el (SSet.yonedaEquiv_const c) l
      ((x.map q).ofEq hoa hc) (slicePointEdge_edgeVertex l).symm
      (congrArg (fun φ : altSlice (SSet.const a : Δ[0] ⟶ S) ⟶ S => φ.app _ el.edge) hg)).symm
  refine ⟨m, σ, hvm, hvz,
    ⟨hleg (pullback.fst qU qU) (pullback.fst σa σa) rfl (pullback.diagonal_fst _)
      (pullback.lift_fst _ _ _) l₁ hw₁,
    hleg (pullback.snd qU qU) (pullback.snd σa σa) pullback.condition.symm
      (pullback.diagonal_snd _) (pullback.lift_snd _ _ _) l₂ hw₂⟩,
    hxe _ _ (pullback.fst σa σa) hjj₁ (pullback.lift_fst _ _ _) l₁ hw₁,
    hxe _ _ (pullback.snd σa σa) hjj₂ (pullback.lift_snd _ _ _) l₂ hw₂,
    fun x h₁ h₂ => ?_, fun _ _ e e' e'' => nonempty_compStruct_of_open hι hm'i e e' e'',
    cw, hcw, ?_, (congrArg (fun x => (slicePointEdge x).edge) hcs).trans rfl⟩
  · -- a point whose two components lie in the open lifts to the preimage
    obtain ⟨e₁⟩ := h₁
    obtain ⟨e₂⟩ := h₂
    obtain ⟨y₁, -, hy₁, -⟩ := hj.exists_edge_lift o e₁
    obtain ⟨y₂, -, hy₂, -⟩ := hj.exists_edge_lift o e₂
    have h : qU.app _ y₁ = qU.app _ y₂ := by
      refine (congrArg (q.app _) hy₁).trans (Eq.trans ?_ (congrArg (q.app _) hy₂).symm)
      exact congrArg (fun φ : K ⟶ S => φ.app _ x) (congrArg (ψ ≫ ·) pullback.condition)
    obtain ⟨y, hy⟩ := InfinityCat.exists_pullback_app y₁ y₂ h
    obtain ⟨x', hx'₁, hx'₂⟩ := InfinityCat.exists_pullback_app x y (r₁ := ψ) (r₂ := jj) <| by
      refine InfinityCat.pullback_app_ext ?_ ?_
      · exact hy₁.symm.trans ((congrArg (j.app _) hy.1).symm.trans
          (congrArg (fun φ : pullback qU qU ⟶ X => φ.app _ y) hjj₁).symm)
      · exact hy₂.symm.trans ((congrArg (j.app _) hy.2).symm.trans
          (congrArg (fun φ : pullback qU qU ⟶ X => φ.app _ y) hjj₂).symm)
    obtain ⟨e⟩ := hm'i.nonempty_edge x'
    exact ⟨(e.map ι).ofEq rfl hx'₁⟩
  · have e : u₀ ≫ v₀ ≫ pullback.map ι ρ σm ρ g' (𝟙 Z) (𝟙 K) (by simp [hg']) (by simp) ≫
        (pullbackSymmetry σm ρ).hom ≫ pullback.fst ρ σm = j ≫ i := by
      rw [pullbackSymmetry_hom_comp_fst, pullback.lift_snd, Category.comp_id]
      rw [pullback.lift_snd]
      exact pullback.lift_snd_assoc _ _ _ _
    exact congrArg (fun φ : U ⟶ Z => φ.app _ o) e

/-- **The diagonal at an affine open is a pushout along the multiplication.** -/
theorem exists_diagonal_pushout [Quasicategory S] {q : X ⟶ S} (hq : leftFibrations q)
    {j : U ⟶ X} [Mono j] (hj : leftFibrations j) {o : U _⦋0⦌} (ho : IsStronglyInitial o)
    {a c : S _⦋0⦌} (hoa : q.app _ (j.app _ o) = a) (l₁ l₂ : Edge a c)
    {w₀ : (pullback (altSlice.forget (SSet.const a : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))) _⦋0⦌} (hw₀ : IsStronglyInitial w₀)
    (hw₁ : (pullback.fst (altSlice.forget (SSet.const a : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))).app _ w₀ = altSlice.edgeVertex a l₁)
    (hw₂ : (pullback.snd (altSlice.forget (SSet.const a : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))).app _ w₀ = altSlice.edgeVertex a l₂)
    {ψ : K ⟶ pullback q q} (hψ : SSet.trivialFibrations ψ) {D : X ⟶ K}
    (hD : D ≫ ψ = pullback.diagonal q) {i : X ⟶ Z} (hi : InfinityCat.IsEquivalence i)
    {ρ : Z ⟶ K} (hρ : leftFibrations ρ) (hiρ : i ≫ ρ = D) :
    ∃ μ : Edge c a, Nonempty (Edge.CompStruct l₁ μ (Edge.id a)) ∧
      Nonempty (Edge.CompStruct l₂ μ (Edge.id a)) ∧
      ∀ w : (pullback ρ (altSlice.forget (SSet.const (D.app _ (j.app _ o)) : Δ[0] ⟶ K))) _⦋0⦌,
        IsStronglyInitial w → ∃ s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ S,
          IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
            s.app _ (unitSquareEdge 0 0 1 0).edge = μ.edge ∧
            s.app _ (unitSquareEdge 0 0 0 1).edge = μ.edge ∧
            s.app _ (unitSquareEdge 1 0 1 1).edge =
              (ψ ≫ pullback.fst q q ≫ q).app _ (slicePointEdge
                ((pullback.snd ρ (altSlice.forget
                  (SSet.const (D.app _ (j.app _ o)) : Δ[0] ⟶ K))).app _ w)).edge := by
  obtain ⟨m, σ, hm, hv, ⟨h₁, h₂⟩, -, -, -, -, cw, hcw, -, hσ⟩ :=
    exists_diagonal_pair hq hj ho hoa l₁ l₂ hw₀ hw₁ hw₂ hψ hD hi hρ hiρ
  have := quasicategory_of_leftFibrations hq
  have hK : leftFibrations (ψ ≫ pullback.fst q q ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (leftFibrations_of_trivialFibrations hψ) (leftFibrations_diagonalObj hq)
  have := quasicategory_of_leftFibrations hK
  exact ⟨_, h₁, h₂, fun w hw => exists_isPushoutSquare_of_initial_slices hK hρ hcw σ hσ hw⟩

end DerivedGeometry

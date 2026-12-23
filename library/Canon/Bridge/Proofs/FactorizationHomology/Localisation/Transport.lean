/-
Gluing transports along small paths into a functor on the fundamental groupoid.
-/
import Canon.Other.Proofs.Lemmas.Topology.LocalSystem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Local transports and the fundamental groupoid

Let `B` be an open cover of a space `X` and let a family of objects `T x` of a category be given
with, for every member of the cover, a transport along the paths inside this member, functorial,
invariant under the homotopies inside the member and equal for two members that both contain
the path.  No property of the space is asked, in particular the small loops may act
non-trivially.  These transports are the restrictions of one functor on the fundamental groupoid
of `X`.

The proof pulls the transports back along maps from real vector spaces, where the convex open
sets turn them into a local system in the sense of `Canon.LocalSystemExtension`.
-/

open CategoryTheory TopologicalSpace unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe v u

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {C : Type u} [Category.{v} C]

/-- Transports along the paths inside the members of a family of open sets, with values in the
morphisms between given objects: functorial, invariant under the homotopies inside a member,
and independent of the member. -/
structure LocalTransport (B : ι → Opens X) (T : X → C) where
  /-- The transport along a path inside a member. -/
  move : ∀ (i : ι) {a b : X} (p : Path a b), (∀ t, p t ∈ B i) → (T a ⟶ T b)
  move_refl : ∀ (i : ι) (a : X) (h : ∀ t, Path.refl a t ∈ B i), move i (Path.refl a) h = 𝟙 _
  move_trans : ∀ (i : ι) {a b c : X} (p : Path a b) (q : Path b c) (hp : ∀ t, p t ∈ B i)
    (hq : ∀ t, q t ∈ B i) (h : ∀ t, p.trans q t ∈ B i),
    move i (p.trans q) h = move i p hp ≫ move i q hq
  move_homotopic : ∀ (i : ι) {a b : X} {p q : Path a b} (H : Path.Homotopy p q)
    (hp : ∀ t, p t ∈ B i) (hq : ∀ t, q t ∈ B i), (∀ z, H z ∈ B i) → move i p hp = move i q hq
  move_agree : ∀ (i j : ι) {a b : X} (p : Path a b) (hi : ∀ t, p t ∈ B i)
    (hj : ∀ t, p t ∈ B j), move i p hi = move j p hj

namespace LocalTransport

variable {B : ι → Opens X} {T : X → C} (D : LocalTransport B T)

theorem exists_eq_eqToHom {A A' B' B'' M : C} {g : A' ⟶ B'} {p : A = A'} {q : B' = B''}
    {r : A = M} {s : M = B''} (h : eqToHom p ≫ g ≫ eqToHom q = eqToHom r ≫ eqToHom s) :
    ∃ e, g = eqToHom e := by
  subst p q r
  exact ⟨s, by simpa using h⟩

/-- Paths with the same values have the same transport. -/
theorem move_congr (i : ι) {a b a' b' : X} (p : Path a b) (q : Path a' b') (ha : a = a')
    (hb : b = b') (h : ∀ t, p t = q t) (hp : ∀ t, p t ∈ B i) (hq : ∀ t, q t ∈ B i) :
    D.move i p hp = eqToHom (congrArg T ha) ≫ D.move i q hq ≫ eqToHom (congrArg T hb.symm) := by
  subst ha hb
  obtain rfl : p = q := Path.ext (funext h)
  simp

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(E, X))

/-- A convex open set of the parameters that `f` sends into a member of the cover, with a
base point. -/
structure Piece (B : ι → Opens X) (f : C(E, X)) where
  /-- The open set. -/
  set : Opens E
  /-- The member of the cover. -/
  idx : ι
  /-- The base point. -/
  base : E
  base_mem : base ∈ set
  convex : Convex ℝ (set : Set E)
  maps : ∀ y ∈ set, f y ∈ B idx

/-- The pieces are ordered by the inclusion of their open sets. -/
instance : Preorder (Piece B f) :=
  Preorder.lift fun P => (P.set : Set E)

theorem Piece.segment_mem (P : Piece B f) {a b : E} (ha : a ∈ P.set) (hb : b ∈ P.set) (t : I) :
    (Path.segment a b).map f.continuous t ∈ B P.idx :=
  P.maps _ (P.convex.segment_subset ha hb
    (Path.range_segment a b ▸ Set.mem_range_self t))

/-- The transport along a segment inside a piece. -/
def seg (P : Piece B f) {a b : E} (ha : a ∈ P.set) (hb : b ∈ P.set) : T (f a) ⟶ T (f b) :=
  D.move P.idx ((Path.segment a b).map f.continuous) (P.segment_mem f ha hb)

/-- The transport along the image of a path inside a piece is that along the segment. -/
theorem move_map_eq_seg (P : Piece B f) {a b : E} (γ : Path a b) (hγ : ∀ t, γ t ∈ P.set)
    (ha : a ∈ P.set) (hb : b ∈ P.set) :
    D.move P.idx (γ.map f.continuous) (fun t => P.maps _ (hγ t)) = D.seg f P ha hb := by
  let G : C(I × I, E) :=
    ⟨fun z => ((1 : ℝ) - z.1) • γ z.2 + (z.1 : ℝ) • Path.segment a b z.2, by fun_prop⟩
  have hG : ∀ z, G z ∈ P.set := fun z => P.convex (hγ z.2)
    (P.convex.segment_subset ha hb (Path.range_segment a b ▸ Set.mem_range_self z.2))
    (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)
  let H : Path.Homotopy γ (Path.segment a b) :=
    { toFun := G
      map_zero_left := fun t => by simp [G]
      map_one_left := fun t => by simp [G]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl <;> simp [G, ← add_smul] }
  exact D.move_homotopic P.idx (H.map f) _ _ fun z => P.maps _ (hG z)

theorem seg_self (P : Piece B f) {a : E} (ha : a ∈ P.set) : D.seg f P ha ha = 𝟙 _ := by
  rw [← D.move_map_eq_seg f P (Path.refl a) (fun _ => ha) ha ha]
  exact D.move_refl P.idx (f a) _

theorem seg_trans (P : Piece B f) {a b c : E} (ha : a ∈ P.set) (hb : b ∈ P.set)
    (hc : c ∈ P.set) : D.seg f P ha hb ≫ D.seg f P hb hc = D.seg f P ha hc := by
  have hγ : ∀ t, ((Path.segment a b).trans (Path.segment b c)) t ∈ P.set := fun t => by
    have := Set.mem_range_self (f := (Path.segment a b).trans (Path.segment b c)) t
    rw [Path.trans_range, Path.range_segment, Path.range_segment] at this
    exact this.elim (fun h => P.convex.segment_subset ha hb h)
      (fun h => P.convex.segment_subset hb hc h)
  rw [← D.move_map_eq_seg f P _ hγ ha hc]
  simp only [seg, Path.map_trans]
  exact (D.move_trans _ _ _ _ _ _).symm

theorem seg_agree (P Q : Piece B f) {a b : E} (ha : a ∈ P.set) (hb : b ∈ P.set)
    (ha' : a ∈ Q.set) (hb' : b ∈ Q.set) : D.seg f P ha hb = D.seg f Q ha' hb' :=
  D.move_agree P.idx Q.idx _ _ _

/-- The diagram on the pieces: the object at the base point, and the transports along the
segments between base points. -/
def diagram : Piece B f ⥤ C where
  obj P := T (f P.base)
  map {P Q} h := D.seg f Q (leOfHom h P.base_mem) Q.base_mem
  map_id P := D.seg_self f P P.base_mem
  map_comp {P Q R} h h' := by
    rw [D.seg_agree f Q R (leOfHom h P.base_mem) Q.base_mem
      (leOfHom h' (leOfHom h P.base_mem)) (leOfHom h' Q.base_mem), D.seg_trans]

instance {P Q : Piece B f} (h : P ⟶ Q) : IsIso ((D.diagram f).map h) :=
  ⟨D.seg f Q Q.base_mem (leOfHom h P.base_mem), (D.seg_trans f Q _ _ _).trans (D.seg_self f Q _),
    (D.seg_trans f Q _ _ _).trans (D.seg_self f Q _)⟩

variable (hcov : ∀ x, ∃ i, x ∈ B i)

include hcov in
theorem exists_piece (y : E) : ∃ P : Piece B f, P.base = y := by
  obtain ⟨i, hi⟩ := hcov (f y)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (f.continuous.continuousAt.preimage_mem_nhds ((B i).isOpen.mem_nhds hi))
  exact ⟨⟨⟨Metric.ball y ε, Metric.isOpen_ball⟩, i, y, Metric.mem_ball_self hε,
    convex_ball y ε, fun z hz => hball hz⟩, rfl⟩

include hcov in
theorem isDownDirectedCover :
    Canon.IsDownDirectedCover fun P : Piece B f => P.set where
  covers y := (exists_piece f hcov y).elim fun P hP => ⟨P, hP ▸ P.base_mem⟩
  directed {P Q} y hP hQ :=
    ⟨⟨P.set ⊓ Q.set, P.idx, y, ⟨hP, hQ⟩, P.convex.inter Q.convex, fun z hz => P.maps z hz.1⟩,
      fun _ h => h.1, fun _ h => h.2, ⟨hP, hQ⟩⟩

/-- The local system of the pieces, extended to the fundamental groupoid of the parameters. -/
def extension : Canon.LocalSystemExtension (fun P : Piece B f => P.set) (D.diagram f) :=
  Canon.LocalSystemExtension.extend (D.diagram f) (isDownDirectedCover f hcov)

/-- The comparison at a point, in a piece based at this point. -/
def germAt (y : E) : T (f y) ≅ (D.extension f hcov).functor.obj ⟨y⟩ :=
  eqToIso (congrArg (fun z => T (f z)) (exists_piece f hcov y).choose_spec.symm) ≪≫
    (D.extension f hcov).germ (exists_piece f hcov y).choose y (by
      have := (exists_piece f hcov y).choose.base_mem
      rwa [(exists_piece f hcov y).choose_spec] at this)

theorem germ_eq (P : Piece B f) {y : E} (hy : y ∈ P.set) :
    ((D.extension f hcov).germ P y hy).hom =
      D.seg f P P.base_mem hy ≫ (D.germAt f hcov y).hom := by
  have key : ∀ (Q : Piece B f) (hQ : Q.base = y) (hyQ : y ∈ Q.set),
      ((D.extension f hcov).germ P y hy).hom = D.seg f P P.base_mem hy ≫
        eqToHom (congrArg (fun z => T (f z)) hQ.symm) ≫
          ((D.extension f hcov).germ Q y hyQ).hom := by
    rintro Q rfl hyQ
    let R : Piece B f := ⟨P.set ⊓ Q.set, P.idx, Q.base, ⟨hy, hyQ⟩, P.convex.inter Q.convex,
      fun z hz => P.maps z hz.1⟩
    have hP := (D.extension f hcov).map_germ (i := R) (j := P) (fun _ h => h.1) Q.base
      ⟨hy, hyQ⟩ hy
    have hQ' := (D.extension f hcov).map_germ (i := R) (j := Q) (fun _ h => h.2) Q.base
      ⟨hy, hyQ⟩ hyQ
    simp only [diagram] at hP hQ'
    rw [D.seg_self] at hQ'
    rw [Category.id_comp] at hQ'
    rw [← hQ'] at hP
    refine Eq.trans ?_ (congrArg (D.seg f P P.base_mem hy ≫ ·) (Category.id_comp _).symm)
    refine Eq.trans ?_ (congrArg (D.seg f P P.base_mem hy ≫ ·) hP)
    refine (Category.id_comp _).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ _) ((D.seg_trans f P _ _ _).trans (D.seg_self f P _)).symm
  exact key _ (exists_piece f hcov y).choose_spec _

/-- The transport between two values of `f`. -/
def tr (a b : E) : T (f a) ⟶ T (f b) :=
  (D.germAt f hcov a).hom ≫ (D.extension f hcov).functor.map (X := ⟨a⟩) (Y := ⟨b⟩)
    (Path.Homotopic.Quotient.mk (Path.segment a b)) ≫ (D.germAt f hcov b).inv

theorem tr_trans (a b c : E) : D.tr f hcov a b ≫ D.tr f hcov b c = D.tr f hcov a c := by
  simp only [tr, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc]
  congr 3
  exact Subsingleton.elim (α := Path.Homotopic.Quotient a c) _ _

theorem tr_self (a : E) : D.tr f hcov a a = 𝟙 _ := by
  simp only [tr, Path.segment_same]
  erw [CategoryTheory.Functor.map_id]
  simp

/-- Inside a piece the transport is the one along the segment. -/
theorem tr_eq_seg (P : Piece B f) {a b : E} (ha : a ∈ P.set) (hb : b ∈ P.set) :
    D.tr f hcov a b = D.seg f P ha hb := by
  let Q : Piece B f := ⟨P.set, P.idx, a, ha, P.convex, P.maps⟩
  have h := (D.extension f hcov).germ_map Q (Path.segment a b) ha hb fun t =>
    P.convex.segment_subset ha hb (Path.range_segment a b ▸ Set.mem_range_self t)
  rw [D.germ_eq f hcov Q ha, D.germ_eq f hcov Q hb, D.seg_self, Category.id_comp] at h
  simp only [tr]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
    ((Category.comp_id _).trans ?_))
  exact D.seg_agree f Q P _ _ _ _

/-- The transports are natural in the parameters. -/
theorem tr_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (g : C(E', E))
    (f' : C(E', X)) (h : ∀ y, f (g y) = f' y) (a b : E') :
    D.tr f' hcov a b = eqToHom (congrArg T (h a).symm) ≫ D.tr f hcov (g a) (g b) ≫
      eqToHom (congrArg T (h b)) := by
  let S : E' → Prop := fun c => D.tr f' hcov a c =
    eqToHom (congrArg T (h a).symm) ≫ D.tr f hcov (g a) (g c) ≫ eqToHom (congrArg T (h c))
  have step : ∀ c c', D.tr f' hcov c c' = eqToHom (congrArg T (h c).symm) ≫
      D.tr f hcov (g c) (g c') ≫ eqToHom (congrArg T (h c')) → S c → S c' := by
    intro c c' hcc hc
    change _ = _ at hc
    change _ = _
    rw [← D.tr_trans f' hcov a c c', hc, hcc, ← D.tr_trans f hcov (g a) (g c) (g c')]
    simp
  have hloc : IsLocallyConstant S := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    obtain ⟨P, hP⟩ := exists_piece f hcov (g c)
    have hc : g c ∈ P.set := hP ▸ P.base_mem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (g.continuous.continuousAt.preimage_mem_nhds (P.set.isOpen.mem_nhds hc))
    let P' : Piece B f' := ⟨⟨Metric.ball c ε, Metric.isOpen_ball⟩, P.idx, c,
      Metric.mem_ball_self hε, convex_ball c ε, fun z hz => h z ▸ P.maps _ (hball hz)⟩
    have small : ∀ c₁ c₂, c₁ ∈ P'.set → c₂ ∈ P'.set → D.tr f' hcov c₁ c₂ =
        eqToHom (congrArg T (h c₁).symm) ≫ D.tr f hcov (g c₁) (g c₂) ≫
          eqToHom (congrArg T (h c₂)) := by
      intro c₁ c₂ h₁ h₂
      have hm : ∀ t, (Path.segment c₁ c₂).map g.continuous t ∈ P.set := fun t =>
        hball (P'.convex.segment_subset h₁ h₂
          (Path.range_segment c₁ c₂ ▸ Set.mem_range_self t))
      rw [D.tr_eq_seg f' hcov P' h₁ h₂, D.tr_eq_seg f hcov P (hball h₁) (hball h₂),
        ← D.move_map_eq_seg f P _ hm (hball h₁) (hball h₂)]
      exact D.move_congr _ _ _ (h c₁).symm (h c₂).symm (fun t => (h _).symm) _ _
    filter_upwards [Metric.ball_mem_nhds c hε] with c' hc'
    exact propext ⟨step c' c (small c' c hc' (Metric.mem_ball_self hε)),
      step c c' (small c c' (Metric.mem_ball_self hε) hc')⟩
  refine (hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ a)
    (Set.mem_univ b)).mp ?_
  change _ = _
  rw [D.tr_self, D.tr_self]
  simp

end Pullback

variable (hcov : ∀ x, ∃ i, x ∈ B i)

/-- The transport along a path. -/
def pathTr {a b : X} (p : Path a b) : T a ⟶ T b :=
  eqToHom (congrArg T p.extend_zero.symm) ≫ D.tr p.extend hcov 0 1 ≫
    eqToHom (congrArg T p.extend_one)

/-- Along a path inside a member the transport is that of the member. -/
theorem pathTr_eq_move (i : ι) {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ B i) :
    D.pathTr hcov p = D.move i p hp := by
  let P : Piece B p.extend := ⟨⊤, i, 0, trivial, convex_univ, fun y _ => hp _⟩
  rw [pathTr, D.tr_eq_seg p.extend hcov P trivial trivial]
  change _ ≫ D.move i ((Path.segment (0 : ℝ) 1).map p.extend.continuous) _ ≫ _ = _
  rw [D.move_congr i ((Path.segment (0 : ℝ) 1).map p.extend.continuous) p p.extend_zero
      p.extend_one (fun t => ?_) _ hp]
  · simp
  · change p.extend (Path.segment (0 : ℝ) 1 t) = p t
    simp [AffineMap.lineMap_apply_module]

theorem pathTr_refl (a : X) : D.pathTr hcov (Path.refl a) = 𝟙 _ := by
  obtain ⟨i, hi⟩ := hcov a
  exact (D.pathTr_eq_move hcov i _ fun _ => hi).trans (D.move_refl i a _)

theorem pathTr_trans {a b c : X} (p : Path a b) (q : Path b c) :
    D.pathTr hcov (p.trans q) = D.pathTr hcov p ≫ D.pathTr hcov q := by
  let g₁ : C(ℝ, ℝ) := ⟨fun t => (Set.projIcc 0 1 zero_le_one t : ℝ) / 2, by fun_prop⟩
  let g₂ : C(ℝ, ℝ) := ⟨fun t => ((Set.projIcc 0 1 zero_le_one t : ℝ) + 1) / 2, by fun_prop⟩
  have h₁ : ∀ t, (p.trans q).extend (g₁ t) = p.extend t := fun t => by
    have := (Set.projIcc 0 1 zero_le_one t).2
    rw [Path.extend_trans_of_le_half _ _ (by simp [g₁]; linarith [this.2])]
    simp only [g₁, ContinuousMap.coe_mk, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact p.extend_extends' _
  have h₂ : ∀ t, (p.trans q).extend (g₂ t) = q.extend t := fun t => by
    have := (Set.projIcc 0 1 zero_le_one t).2
    rw [Path.extend_trans_of_half_le _ _ (by simp [g₂]; linarith [this.1])]
    simp only [g₂, ContinuousMap.coe_mk, mul_div_cancel₀ _ (two_ne_zero' ℝ), add_sub_cancel_right]
    exact q.extend_extends' _
  simp only [pathTr, D.tr_comp (p.trans q).extend hcov g₁ p.extend h₁ 0 1,
    D.tr_comp (p.trans q).extend hcov g₂ q.extend h₂ 0 1, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  have e₀ : g₁ 0 = 0 := by simp [g₁]
  have e₁ : g₂ 1 = 1 := by simp [g₂]
  have em : g₁ 1 = g₂ 0 := by simp [g₁, g₂]
  have gen : ∀ (s s' m m' e e' : ℝ), s = s' → m = m' → e = e' →
      ∀ (q₀ : T a = T ((p.trans q).extend s)) (q₁ : T ((p.trans q).extend m) =
        T ((p.trans q).extend m')) (q₂ : T ((p.trans q).extend e) = T c)
        (r₀ : T a = T ((p.trans q).extend s')) (r₂ : T ((p.trans q).extend e') = T c),
        eqToHom q₀ ≫ D.tr _ hcov s m ≫ eqToHom q₁ ≫ D.tr _ hcov m' e ≫ eqToHom q₂ =
          eqToHom r₀ ≫ D.tr _ hcov s' e' ≫ eqToHom r₂ := by
    rintro s s' m m' e e' rfl rfl rfl q₀ q₁ q₂ r₀ r₂
    rw [eqToHom_refl, Category.id_comp, ← Category.assoc (D.tr _ hcov s m), D.tr_trans]
  exact (gen _ _ _ _ _ _ e₀ em e₁ _ _ _ _ _).symm

theorem pathTr_homotopic {a b : X} {p q : Path a b} (H : Path.Homotopy p q) :
    D.pathTr hcov p = D.pathTr hcov q := by
  let P := Set.projIcc (0 : ℝ) 1 zero_le_one
  let F : C(ℝ × ℝ, X) := ⟨fun z => H (P z.1, P z.2),
    H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))⟩
  have hp : ∀ t, F (0, t) = p.extend t := fun t => by
    change H (P 0, P t) = p (P t)
    simp [P, Set.projIcc_left]
  have hq : ∀ t, F (1, t) = q.extend t := fun t => by
    change H (P 1, P t) = q (P t)
    simp [P, Set.projIcc_right]
  have hside : ∀ (t : ℝ) (c : X), (∀ u, F (u, t) = c) →
      ∀ u u', ∃ e, D.tr F hcov (u, t) (u', t) = eqToHom e := by
    intro t c hc u u'
    have h := D.tr_comp F hcov ⟨fun s : ℝ => (s, t), by fun_prop⟩ (ContinuousMap.const ℝ c)
      hc u u'
    have h' := D.tr_comp F hcov (ContinuousMap.const ℝ (0, t)) (ContinuousMap.const ℝ c)
      (fun _ => hc 0) u u'
    rw [h] at h'
    simp only [ContinuousMap.const_apply, ContinuousMap.coe_mk, D.tr_self, Category.id_comp] at h'
    exact exists_eq_eqToHom h'
  obtain ⟨e₀, h₀⟩ := hside 0 a (fun u => by simp [F, P, Set.projIcc_left]) 0 1
  obtain ⟨e₁, h₁⟩ := hside 1 b (fun u => by simp [F, P, Set.projIcc_right]) 0 1
  have key : D.tr F hcov (0, 0) (0, 1) ≫ D.tr F hcov (0, 1) (1, 1) =
      D.tr F hcov (0, 0) (1, 0) ≫ D.tr F hcov (1, 0) (1, 1) := by
    rw [D.tr_trans, D.tr_trans]
  rw [h₀, h₁] at key
  simp only [pathTr, D.tr_comp F hcov ⟨fun t : ℝ => ((0 : ℝ), t), by fun_prop⟩ p.extend hp 0 1,
    D.tr_comp F hcov ⟨fun t : ℝ => ((1 : ℝ), t), by fun_prop⟩ q.extend hq 0 1,
    ContinuousMap.coe_mk, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [comp_eqToHom_iff] at key
  rw [key]
  simp

end LocalTransport

end FactorizationHomology.Bridge

end

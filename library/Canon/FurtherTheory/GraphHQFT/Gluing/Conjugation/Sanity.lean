import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugationMap
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoopColouring
import Canon.Lemmas.TorusBundle.Aspherical

/-!
# Tests for the conjugation of coloured `G`-graphs

* If `X` is a `K(G, 1)`, here a closed manifold, then the conjugate is made with any self-map of `X`
  that acts on `G` by `α ↦ κ⁻¹ α κ`.  The elements of detours and the degrees of tracks are
  conjugated.
* Conjugation by `1` and by a product are the identity and two conjugations, up to isomorphisms over
  the identity of the manifold.
* Conjugation on a part of the manifold, such as one of its components.  On a part and then on the
  rest it is conjugation on the whole.
* The labels of a graph coloured by the lines of a group, and a coloured loop in the 3-sphere that
  a conjugation changes.
-/

namespace FurtherTheory.GraphHQFT.ConjugationSanity

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace HQFT GGraph
open scoped Manifold

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {κ κ' : G} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

section Maps

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y} {h h' h'' : BasedMap X x X {x}}

theorem compClass_congr (H : h.1.HomotopicRel h'.1 {x}) (m : BasedMap.HomotopyClass X x Y A) :
    compClass h m = compClass h' m := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep m
  exact Quotient.sound (H.map fun F =>
    ⟨F.toHomotopy.compContinuousMap f.1, fun t y hy => F.eq_fst t (f.2 y hy)⟩)

theorem compClass_eq_self (H : h.1.HomotopicRel (.id X) {x}) (m : BasedMap.HomotopyClass X x Y A) :
    compClass h m = m := by
  refine (compClass_congr (h' := ⟨.id X, fun _ h => h⟩) H m).trans ?_
  obtain ⟨f, rfl⟩ := Quotient.exists_rep m
  rfl

theorem compClass_comp (H : h''.1.HomotopicRel (h'.1.comp h.1) {x})
    (m : BasedMap.HomotopyClass X x Y A) : compClass h'' m = compClass h' (compClass h m) := by
  refine (compClass_congr (h' := compMap h' h) H m).trans ?_
  obtain ⟨f, rfl⟩ := Quotient.exists_rep m
  rfl

theorem piecewiseClass_eq_left {D : Clopens Y} (hD : ∀ y, y ∈ D)
    (f g : BasedMap.HomotopyClass X x Y A) : piecewiseClass D f g = f := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep f
  obtain ⟨g, rfl⟩ := Quotient.exists_rep g
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => if_pos (hD y)))

theorem piecewiseClass_eq_right {D : Clopens Y} (hD : ∀ y, y ∉ D)
    (f g : BasedMap.HomotopyClass X x Y A) : piecewiseClass D f g = g := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep f
  obtain ⟨g, rfl⟩ := Quotient.exists_rep g
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => if_neg (hD y)))

end Maps

section Colours

variable {P : GGraph X x}

/-- Isomorphisms of the colours of all tracks that agree along detours and with the morphisms of
coupons give an isomorphism over the identity. -/
theorem exists_iso_of_colours {m m'} (hm : m = m') (u : Colouring S φ { P with mapClass := m })
    (u' : Colouring S φ { P with mapClass := m' })
    (w : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
      u.colour (p := p) γ ≅ u'.colour (p := p) γ)
    (hi : ∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour q p) (γ : P.Track p (.inl r))
      (γ' : P.Track q (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha ha'),
      u.iso (p := q) (q := p) β γ γ' hγ a ha ≪≫ (S.action.F a).mapIso (w γ) =
        w γ' ≪≫ u'.iso (p := q) (q := p) β γ γ' hγ a ha')
    (hh : ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
      let E (top : Bool) : u.base (p := p) γ top ≅ u'.base (p := p) γ top :=
        tensorIso (𝟭 C) rfl fun i => signedIso (𝟭 C) (w (leg γ top i)) rfl
      u.hom (p := p) γ ≫ (E true).hom = (E false).hom ≫ u'.hom (p := p) γ) :
    ∃ f : ColouredXGraph.Iso (S := S) (φ := φ) ⟨{ P with mapClass := m }, u⟩
      ⟨{ P with mapClass := m' }, u'⟩, ∀ w, f.toDiffeomorph w = w := by
  subst hm
  obtain ⟨F, hF⟩ := (exists_iso_refl_iff (P := { P with mapClass := m }) u u').2
    ⟨w, fun β γ γ' hγ a ha => hi β γ γ' hγ a ha ha, hh⟩
  exact ⟨F, fun w => by rw [hF]; rfl⟩

/-- A colouring is determined by its colours, isomorphisms and morphisms. -/
theorem coloured_ext {m m'} (hm : m = m') {u : Colouring S φ { P with mapClass := m }}
    {u' : Colouring S φ { P with mapClass := m' }}
    (hc : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
      u.colour (p := p) γ = u'.colour (p := p) γ)
    (hi : ∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r)) γ'
      hγ a ha ha', HEq (u.iso (p := p) (q := q) β γ γ' hγ a ha)
        (u'.iso (p := p) (q := q) β γ γ' hγ a ha'))
    (hh : ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
      HEq (u.hom (p := p) γ) (u'.hom (p := p) γ)) :
    (⟨{ P with mapClass := m }, u⟩ : ColouredXGraph S φ) = ⟨{ P with mapClass := m' }, u'⟩ := by
  subst hm
  obtain ⟨⟨c, _, i, _, _⟩, l, _⟩ := u
  obtain ⟨⟨c', _, i', _, _⟩, l', _⟩ := u'
  obtain rfl : @c = @c' := by
    funext p r γ
    exact hc γ
  obtain rfl : @i = @i' := by
    funext p q r β γ γ' hγ a ha
    exact eq_of_heq (hi β γ γ' hγ a ha ha)
  obtain rfl : @l = @l' := by
    funext p c γ
    exact eq_of_heq (hh γ)
  rfl

end Colours

section Laws

variable (P : ColouredXGraph S φ)

/-- A self-map that is homotopic to the identity gives an isomorphic graph. -/
theorem exists_iso_conjugate (a : Σ c : G, InnerMap φ c) (h₁ : 1 = a.1)
    (H : a.2.1.1.HomotopicRel (.id X) {x}) :
    ∃ f : P.Iso ⟨P.toXGraph.conjugate a.2, P.colouring.conjugate a.2⟩,
      ∀ w, f.toDiffeomorph w = w := by
  let u := P.colouring
  refine exists_iso_of_colours (P := P.toXGraph) (compClass_eq_self H _).symm u (u.conjugate a.2)
    (fun {p r} γ => S.action.oneIso h₁ (u.colour γ)) (fun {p q r} β γ γ' hγ a ha ha' => ?_)
    fun {p c} γ => ?_
  · subst ha
    exact S.action.conjIso_oneIso h₁ h₁ _ _
  · have hE : ∀ top, (tensorIso (𝟭 C)
          (X := fun i => signed (((P.graph.legs c top).get i).2 != top) (u.colour (leg γ top i)))
          (Y := fun i => signed (((P.graph.legs c top).get i).2 != top)
            ((S.action.F a.1).obj (u.colour (leg γ top i)))) rfl fun i =>
          signedIso (𝟭 C) (S.action.oneIso h₁ (u.colour (leg γ top i))) rfl) ≪≫
        u.conjugateBase a.2 γ top = S.action.oneIso h₁ (u.base γ top) := fun top =>
      (tensorIso_trans_refl _ _).trans (tensorIso_oneIso S.action h₁ _)
    exact comp_hom_of_trans _ _ (u.conjugateBase a.2 γ false) (u.conjugateBase a.2 γ true)
      ((congrArg (u.hom γ ≫ Iso.hom ·) (hE true)).trans ((S.action.oneIso_naturality _ _).trans
        (congrArg (Iso.hom · ≫ (S.action.F _).map (u.hom γ)) (hE false).symm)))

/-- The composite of two self-maps gives the conjugate of a conjugate. -/
theorem exists_iso_conjugate_conjugate (a a' a'' : Σ c : G, InnerMap φ c) (h₂ : a'.1 * a.1 = a''.1)
    (H : a''.2.1.1.HomotopicRel (a'.2.1.1.comp a.2.1.1) {x}) :
    ∃ f : ColouredXGraph.Iso (S := S) (φ := φ)
      ⟨P.toXGraph.conjugate a''.2, P.colouring.conjugate a''.2⟩
      ⟨(P.toXGraph.conjugate a.2).conjugate a'.2,
        (P.colouring.conjugate a.2).conjugate (P := P.toXGraph.conjugate a.2) a'.2⟩,
      ∀ w, f.toDiffeomorph w = w := by
  obtain ⟨c, h⟩ := a
  obtain ⟨c', h'⟩ := a'
  obtain ⟨c'', h''⟩ := a''
  let u := P.colouring
  let u' := u.conjugate h
  refine exists_iso_of_colours (P := P.toXGraph) (compClass_comp H _) (u.conjugate h'')
    (u'.conjugate (P := P.toXGraph.conjugate h) h')
    (fun {p r} γ => S.action.splitIso h₂ (u.colour γ))
    (fun {p q r} β γ γ' hγ a ha ha' => S.action.splitIso_conjIso h₂ h₂ _ _ _ _) fun {p c₀} γ => ?_
  have hE : ∀ top, (tensorIso (𝟭 C) (X := fun i => signed (((P.graph.legs c₀ top).get i).2 != top)
        ((S.action.F c'').obj (u.colour (leg γ top i))))
      (Y := fun i => signed (((P.graph.legs c₀ top).get i).2 != top)
        ((S.action.F c').obj (u'.colour (p := p) (leg γ top i)))) rfl fun i =>
          signedIso (𝟭 C) (S.action.splitIso h₂ (u.colour (leg γ top i))) rfl) ≪≫
      u'.conjugateBase (P := P.toXGraph.conjugate h) h' γ top = tensorIso (S.action.F _)
        (Y := fun i => signed (((P.graph.legs c₀ top).get i).2 != top) (u'.colour (leg γ top i)))
        rfl fun i => signedIso (S.action.F _)
          (S.action.splitIso h₂ (u.colour (leg γ top i))) rfl :=
    fun top => tensorIso_trans_refl _ _
  refine comp_hom_of_trans _ _ (u'.conjugateBase (P := P.toXGraph.conjugate h) h' γ false)
    (u'.conjugateBase (P := P.toXGraph.conjugate h) h' γ true) ?_
  refine (congrArg ((u.conjugate h'').hom γ ≫ Iso.hom ·) (hE true)).trans (Eq.trans ?_
    (congrArg (Iso.hom · ≫ (S.action.F _).map (u'.hom γ)) (hE false).symm))
  refine S.action.comp_hom_eq h₂ (g := u.conjugateBase h γ false)
    (g' := u.conjugateBase h γ true) (m := u.hom γ) (by simp [u', Colouring.conjugate]) ?_
  have hB : ∀ top, S.action.compIso h₂ _ (u.conjugateBase h γ top) =
      u.conjugateBase h'' γ top := fun top =>
    compIso_splitIso_signed S.action h₂ (s := fun i => ((P.graph.legs c₀ top).get i).2 != top)
      (X := fun i => u.colour (leg γ top i))
  refine (congrArg ((u.conjugate h'').hom γ ≫ Iso.hom ·) (hB true)).trans (Eq.trans ?_
    (congrArg (Iso.hom · ≫ (S.action.F _).map (u.hom γ)) (hB false).symm))
  simp [Colouring.conjugate]

/-- **Conjugation by `1`** gives an isomorphic graph. -/
theorem exists_iso_conjugate_one :
    ∃ f : P.Iso (P.conjugate 1), ∀ w, f.toDiffeomorph w = w := by
  by_cases h : ∃ a : InnerMap φ (1 : G)⁻¹, ∀ b : InnerMap φ (1 : G)⁻¹, b.1.1.HomotopicRel a.1.1 {x}
  · have e : conjugationMap φ 1 = ⟨1⁻¹, h.choose⟩ := dif_pos h
    unfold ColouredXGraph.conjugate
    rw [e]
    refine exists_iso_conjugate P ⟨_, h.choose⟩ inv_one.symm
      (h.choose_spec ⟨⟨.id X, fun _ h => h⟩, fun α => ?_⟩).symm
    rw [inv_one, inv_one, one_mul, mul_one]
    exact congrArg φ (congrArg MulOpposite.op (Surface.MapOfEq.mapOfEq_id _))
  · unfold ColouredXGraph.conjugate
    rw [show conjugationMap φ 1 = _ from dif_neg h]
    exact exists_iso_conjugate P _ rfl (.refl _)

/-- The conjugate of an invertible coupon is invertible. -/
theorem isIso_hom_conjugate (κ : G) {p : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track p (.inr c)) [IsIso (P.colouring.hom γ)] :
    IsIso ((P.conjugate κ).colouring.hom (p := p) (c := c) γ) :=
  (P.colouring.conjugateBase _ γ false ≪≫ (S.action.F _).mapIso (asIso (P.colouring.hom γ)) ≪≫
    (P.colouring.conjugateBase _ γ true).symm).isIso_hom

end Laws

section Aspherical

variable (P : ColouredXGraph S φ) [T2Space X] [CompactSpace X] {n : ℕ}
  [hn : ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (hX : IsEilenbergMacLaneOneB G X)

include hn hX

/-- **Aspherical spaces.**  If `X` is a `K(G, 1)`, then the conjugate by `κ` is what any self-map of
`X` gives that acts on `G` by `α ↦ κ⁻¹ α κ`, and there are such maps. -/
theorem eq_conjugate_iff (κ : G) (Q : ColouredXGraph S φ) : Q = P.conjugate κ ↔
    ∃ h : InnerMap φ κ⁻¹, Q = ⟨P.toXGraph.conjugate h, P.colouring.conjugate h⟩ := by
  obtain ⟨h, e, H⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX κ
  have e' : P.conjugate κ = ⟨P.toXGraph.conjugate h, P.colouring.conjugate h⟩ := by
    unfold ColouredXGraph.conjugate
    rw [e]
  refine ⟨fun hQ => ⟨h, hQ.trans e'⟩, ?_⟩
  rintro ⟨h', rfl⟩
  exact (coloured_ext (compClass_congr (H h') _) (fun _ => rfl) (fun _ _ _ _ _ _ _ => .rfl)
    fun _ => .rfl).trans e'.symm

/-- The element `β` of a detour becomes `κ⁻¹ β κ`. -/
theorem elem_conjugate (κ : G) {p q : P.Point} (β : P.Detour p q) :
    elem φ (P := (P.conjugate κ).toXGraph) (p := p) (q := q) β = κ⁻¹ * elem φ β * κ := by
  obtain ⟨h, e, -⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX κ
  refine (GGraph.elem_conjugate _ β).trans ?_
  rw [e, inv_inv]

/-- The degree `μ` of a track becomes `κ⁻¹ μ κ`. -/
theorem degree_conjugate (κ : G) {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) :
    degree φ (P := (P.conjugate κ).toXGraph) (p := p) (r := r) γ = κ⁻¹ * degree φ γ * κ :=
  elem_conjugate (n := n) P hX κ _

/-- **Conjugation by a product** is conjugation by the first and then by the second factor, up to an
isomorphism. -/
theorem exists_iso_conjugate_mul (κ κ' : G) :
    ∃ f : (P.conjugate (κ * κ')).Iso ((P.conjugate κ).conjugate κ'),
      ∀ w, f.toDiffeomorph w = w := by
  obtain ⟨h, e, -⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX κ
  obtain ⟨h', e', -⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX κ'
  obtain ⟨h'', e'', H⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX (κ * κ')
  refine exists_iso_conjugate_conjugate P (conjugationMap φ κ) (conjugationMap φ κ') _ ?_ ?_
  · rw [e, e', e'']
    exact (mul_inv_rev κ κ').symm
  · rw [e, e', e'']
    refine (H ⟨compMap h'.1 h.1, fun α => ?_⟩).symm
    have hα : FundamentalGroup.Concat.map (compMap h'.1 h.1).1 ((compMap h'.1 h.1).2 x rfl) α =
        .map h'.1.1 (h'.1.2 x rfl) (.map h.1.1 (h.1.2 x rfl) α) := by
      obtain ⟨p, rfl⟩ := α.exists_mk_eq
      simp only [FundamentalGroup.Concat.map_mk]
      rfl
    rw [hα, h'.2, h.2]
    group

end Aspherical

section Part

omit [Preadditive C] [RightRigidCategory C] in
theorem conjIso_heq (T : GroupAction G C) {a b b' c d : G} {A B B' : C} (hB : B = B') (hb : b = b')
    {f : A ≅ (T.F b).obj B} {f' : A ≅ (T.F b').obj B'} (hf : HEq f f') (h : d * b = a * c)
    (h' : d * b' = a * c) : HEq (T.conjIso h f) (T.conjIso h' f') := by
  subst hB hb hf
  rfl

section

variable {P : GGraph X x} {D : Clopens P.space.W} {m : Bool → BasedMap.HomotopyClass X x
    ↥P.graph.supportᶜ (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
  (v : ∀ b, Colouring S φ { P with mapClass := m b }) {b : Bool}

theorem colour_piecewise {p : P.Point} (hp : side D p = b) {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) :
    (Colouring.piecewise D v).colour (p := p) γ = (v b).colour (p := p) γ :=
  congrArg (fun b => (v b).colour (p := p) γ) hp

theorem elem_part {p q : P.Point} (hp : side D p = b) {β : P.Detour p q} {a : G}
    (ha : elem φ (P := P.piecewise D m) (p := p) (q := q) β = a) :
    elem φ (P := { P with mapClass := m b }) (p := p) (q := q) β = a := by
  subst hp
  exact (elem_piecewise D β).symm.trans ha

theorem iso_piecewise {p q : P.Point} (hp : side D p = b) {r : Fin P.graph.arcs} (β : P.Detour p q)
    (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') {a : G} (ha) :
    HEq ((Colouring.piecewise D v).iso (p := p) (q := q) β γ γ' hγ a ha)
      ((v b).iso (p := p) (q := q) β γ γ' hγ a (elem_part hp ha)) := by
  have key : ∀ {b₁ b₂} (e : b₂ = b₁) (e₁ : b₁ = b) (ha ha'),
      HEq (pieceIso v e (p := p) (q := q) β γ γ' hγ a ha)
        ((v b).iso (p := p) (q := q) β γ γ' hγ a ha') := by
    rintro _ _ rfl rfl ha ha'
    exact heq_of_eq (pieceIso_rfl v β γ γ' hγ a ha)
  exact key (side_eq D β) hp _ _

theorem iso_conjugate_piecewise {c : G} (h : InnerMap φ c) {p q : P.Point} (hp : side D p = b)
    {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r))
    (hγ : β.trans γ = γ') {a : G} (ha ha') :
    HEq (((Colouring.piecewise D v).conjugate h).iso (p := p) (q := q) β γ γ' hγ a ha)
      (((v b).conjugate h).iso (p := p) (q := q) β γ γ' hγ a ha') := by
  subst hp
  refine conjIso_heq S.action (congrArg (fun b => (v b).colour (p := q) γ) (side_eq D β))
    (elem_piecewise D β) ((iso_piecewise v rfl β γ γ' hγ _).trans ?_) _ _
  have key : ∀ {a a'} (_ : a = a') (ha ha'),
      HEq ((v (side D p)).iso (p := p) (q := q) β γ γ' hγ a ha)
        ((v (side D p)).iso (p := p) (q := q) β γ γ' hγ a' ha') := by
    rintro _ _ rfl _ _
    rfl
  exact key (elem_piecewise D β) _ _

theorem hom_conjugate_piecewise {c : G} (h : InnerMap φ c) {p : P.Point} (hp : side D p = b)
    {d : Fin P.graph.coupons} (γ : P.Track p (.inr d)) :
    HEq (((Colouring.piecewise D v).conjugate h).hom (p := p) (c := d) γ)
      (((v b).conjugate h).hom (p := p) (c := d) γ) := by
  subst hp
  rfl

theorem piecewise_eq (hD : ∀ p : P.Point, side D p = b)
    (hm : piecewiseClass (P.offGraph D) (m true) (m false) = m b) :
    (⟨P.piecewise D m, .piecewise D v⟩ : ColouredXGraph S φ) =
      ⟨{ P with mapClass := m b }, v b⟩ := by
  exact coloured_ext hm (fun {p _} γ => colour_piecewise v (hD p) γ)
    (fun {p q _} β γ γ' hγ a ha _ => iso_piecewise v (hD p) β γ γ' hγ ha)
    fun {p _} γ => congr_arg_heq (fun b => (v b).hom (p := p) γ) (hD p)

end

variable (P : ColouredXGraph S φ) (κ : G)

/-- Conjugation on the whole manifold is conjugation. -/
theorem conjugateOn_top : P.conjugateOn κ ⊤ = P.conjugate κ := by
  classical
  have hD : ∀ y, y ∈ P.offGraph ⊤ := fun _ => trivial
  exact piecewise_eq _ (b := true) (fun _ => decide_eq_true trivial) (piecewiseClass_eq_left hD _ _)

/-- Conjugation on the empty part changes nothing. -/
theorem conjugateOn_bot : P.conjugateOn κ ⊥ = P := by
  classical
  have hD : ∀ y, y ∉ P.offGraph ⊥ := fun _ => id
  exact piecewise_eq _ (b := false) (fun _ => decide_eq_false id) (piecewiseClass_eq_right hD _ _)

open Classical in
/-- The elements of the detours in the part are those of the conjugate, the others are kept. -/
theorem elem_conjugateOn (D : Clopens P.space.W) {p q : P.Point} (β : P.Detour p q) :
    elem φ (P := (P.conjugateOn κ D).toXGraph) (p := p) (q := q) β =
      if (p : P.space.W) ∈ D then elem φ (P := (P.conjugate κ).toXGraph) (p := p) (q := q) β
        else elem φ β := by
  refine (elem_piecewise (φ := φ) D (m := fun b => bif b then (P.conjugate κ).mapClass
    else P.mapClass) β).trans ?_
  by_cases hp : (p : P.space.W) ∈ D
  · rw [if_pos hp, show side D p = true from decide_eq_true hp]
    rfl
  · rw [if_neg hp, show side D p = false from decide_eq_false hp]

open Classical in
/-- On a component of the manifold the colours are those of the conjugate, elsewhere they are
kept. -/
theorem exists_conjugateOn_component (w : P.space.W) : ∃ D : Clopens P.space.W,
    (D : Set P.space.W) = connectedComponent w ∧ ∀ {p : P.Point} {r : Fin P.graph.arcs}
      (γ : P.Track p (.inl r)), (P.conjugateOn κ D).colouring.colour (p := p) (r := r) γ =
        if (p : P.space.W) ∈ connectedComponent w then
          (P.conjugate κ).colouring.colour (p := p) (r := r) γ else P.colouring.colour γ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.space.W
  refine ⟨⟨connectedComponent w, isClosed_connectedComponent, isOpen_connectedComponent⟩, rfl,
    fun {p r} γ => ?_⟩
  split_ifs with hp
  · exact colour_piecewise _ (decide_eq_true hp) γ
  · exact colour_piecewise _ (decide_eq_false hp) γ

/-- Conjugation on a part and then on the rest is conjugation on the whole manifold. -/
theorem conjugateOn_conjugateOn_compl (D : Clopens P.space.W) :
    (P.conjugateOn κ D).conjugateOn κ (Dᶜ : Clopens P.space.W) = P.conjugate κ := by
  classical
  let Q := P.conjugateOn κ D
  let V : ∀ b, Colouring S φ { P.toXGraph with
      mapClass := bif b then (P.conjugate κ).mapClass else P.mapClass } := fun
    | true => (P.conjugate κ).colouring
    | false => P.colouring
  let V' : ∀ b, Colouring S φ { Q.toXGraph with
      mapClass := bif b then (Q.conjugate κ).mapClass else Q.mapClass } := fun
    | true => (Q.conjugate κ).colouring
    | false => Q.colouring
  have hD : ∀ {p : P.Point} {b}, side D p = b → side (P := P.toXGraph) Dᶜ p = !b := by
    rintro p b rfl
    by_cases h : (p : P.space.W) ∈ D
    · rw [show side D p = true from decide_eq_true h]
      exact decide_eq_false (not_not_intro h)
    · rw [show side D p = false from decide_eq_false h]
      exact decide_eq_true h
  refine coloured_ext (P := P.toXGraph) ?_ (fun {p r} γ => ?_)
    (fun {p q r} β γ γ' hγ a ha ha' => ?_) fun {p c} γ => ?_
  · obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
    have h₁ : Q.mapClass = BasedMap.HomotopyClass.mk (piecewiseMap (P.offGraph D)
        (compMap (conjugationMap φ κ).2.1 f) f) := by
      show piecewiseClass (P.offGraph D) (compClass _ P.mapClass) P.mapClass = _
      rw [← hf]
      rfl
    show piecewiseClass (P.offGraph Dᶜ) (compClass _ Q.mapClass) Q.mapClass = _
    rw [h₁, ← hf]
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => ?_))
    by_cases hy : y ∈ P.offGraph D
    · refine (if_neg (not_not_intro hy)).trans (if_pos hy)
    · exact (if_pos hy).trans (congrArg (conjugationMap φ κ).2.1.1 (if_neg hy))
  · cases hb : side D p
    · exact (colour_piecewise V' (hD hb) γ).trans
        (congrArg (S.action.F _).obj (colour_piecewise V hb γ))
    · exact (colour_piecewise V' (hD hb) γ).trans (colour_piecewise V hb γ)
  · cases hb : side D p
    · exact (iso_piecewise V' (hD hb) β γ γ' hγ ha).trans
        (iso_conjugate_piecewise V _ hb β γ γ' hγ _ ha')
    · exact (iso_piecewise V' (hD hb) β γ γ' hγ ha).trans
        (iso_piecewise V hb β γ γ' hγ _)
  · cases hb : side D p
    · exact (congr_arg_heq (fun b => (V' b).hom (p := p) γ) (hD hb)).trans
        (hom_conjugate_piecewise V _ hb γ)
    · exact (congr_arg_heq (fun b => (V' b).hom (p := p) γ) (hD hb)).trans
        (congr_arg_heq (fun b => (V b).hom (p := p) γ) hb)

end Part

section Lines

/-- **The lines of a group.**  If `X` is a `K(G, 1)`, the label `a` of a track becomes `κ⁻¹ a κ`. -/
theorem label_conjugate [T2Space X] [CompactSpace X] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (hX : IsEilenbergMacLaneOneB G X)
    (P : ColouredXGraph (conjLines k G) φ) (κ : G) {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) :
    ((P.conjugate κ).colouring.colour (p := p) (r := r) γ).as =
      κ⁻¹ * (P.colouring.colour γ).as * κ := by
  obtain ⟨h, e, -⟩ := exists_conjugationMap_eq (φ := φ) (n := n) hX κ
  refine (PointedSkel.action_F_obj_as _ _ _).trans ?_
  rw [e, MulAut.conj_apply, inv_inv]

theorem exists_loopGraph_label_ne : ∃ (M : BordismB.ClosedOrientedManifold 3) (x : M.carrier)
    (κ : FundamentalGroup.Concat M.carrier x) (p : Path x x)
    (v : Colouring (conjLines ℚ (FundamentalGroup.Concat M.carrier x)) (.refl _)
      (loopGraph p).toGGraph),
    IsEilenbergMacLaneOneB (FundamentalGroup.Concat M.carrier x) M.carrier ∧
      ((ColouredXGraph.conjugate ⟨_, v⟩ κ).colouring.colour (p := loopPoint p) (loopTrack p)).as ≠
        (v.colour (loopTrack p)).as := by
  obtain ⟨M, x, a, b, hM, hab, -⟩ := TorusBundle.exists_isEilenbergMacLaneOneB_conj_ne
  obtain ⟨p, rfl⟩ := b.exists_mk_eq
  obtain ⟨v⟩ := nonempty_colouring_loopGraph (φ := .refl _) (p := p) (S := conjLines ℚ _)
    (V := ⟨.mk p⟩) rfl
  refine ⟨M, x, a, p, v, hM, fun e => hab ?_⟩
  have e₁ : (v.colour (loopTrack p)).as = .mk p :=
    (show (v.colour (loopTrack p)).as = _ from v.colour_mem (loopTrack p)).trans
      (degree_loopTrack (.refl _) p)
  have e₂ : a⁻¹ * .mk p * a = .mk p := (congrArg (a⁻¹ * · * a) e₁).symm.trans
    ((label_conjugate (n := 3) hM ⟨_, v⟩ a (loopTrack p)).symm.trans (e.trans e₁))
  rw [e₂, eq_mul_inv_iff_mul_eq, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, e₂]

/-- **Example.**  For some closed 3-manifold `X` that is a `K(G, 1)`, a conjugation changes the
label of a coloured loop in the 3-sphere. -/
theorem exists_label_conjugate_ne : ∃ (M : BordismB.ClosedOrientedManifold 3) (x : M.carrier)
    (κ : FundamentalGroup.Concat M.carrier x)
    (P : ColouredXGraph (conjLines ℚ (FundamentalGroup.Concat M.carrier x)) (.refl _))
    (p : P.Point) (r : Fin P.graph.arcs) (γ : P.Track p (.inl r)),
    IsEilenbergMacLaneOneB (FundamentalGroup.Concat M.carrier x) M.carrier ∧
      P.space = FieldTheoryResults.SurgeryHQFT.sphereBare.toCobordism ∧
      ((P.conjugate κ).colouring.colour (p := p) (r := r) γ).as ≠ (P.colouring.colour γ).as :=
  let ⟨M, x, κ, p, v, hM, h⟩ := exists_loopGraph_label_ne
  ⟨M, x, κ, ⟨_, v⟩, loopPoint p, roundLoop.arc, loopTrack p, hM, rfl, h⟩

/-- **Example.**  A closed component `D` that meets the graph, and a conjugation on `D` that changes
a label. -/
theorem exists_label_conjugateOn_ne : ∃ (M : BordismB.ClosedOrientedManifold 3) (x : M.carrier)
    (κ : FundamentalGroup.Concat M.carrier x)
    (P : ColouredXGraph (conjLines ℚ (FundamentalGroup.Concat M.carrier x)) (.refl _))
    (D : Clopens P.space.W) (p : P.Point) (r : Fin P.graph.arcs) (γ : P.Track p (.inl r)),
    (∃ w ∈ P.graph.support, D = connectedComponent w) ∧
      Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W) ∧
      ((P.conjugateOn κ D).colouring.colour (p := p) (r := r) γ).as ≠
        (P.colouring.colour γ).as := by
  obtain ⟨M, x, κ, p, v, -, h⟩ := exists_loopGraph_label_ne
  obtain ⟨D, hD, hc⟩ := exists_conjugateOn_component ⟨_, v⟩ κ (loopPoint p).1
  refine ⟨M, x, κ, ⟨_, v⟩, D, loopPoint p, roundLoop.arc, loopTrack p,
    ⟨_, roundLoop.cyl_mem_support 0, hD.trans ((roundLoop.connectedComponent_eq_univ _).trans
      (roundLoop.connectedComponent_eq_univ _).symm)⟩,
    roundLoop.boundary_eq_empty ▸ disjoint_empty _, fun e => h (Eq.trans ?_ e)⟩
  exact congrArg PointedSkel.as ((hc (loopTrack p)).trans (if_pos mem_connectedComponent)).symm

end Lines

end FurtherTheory.GraphHQFT.ConjugationSanity

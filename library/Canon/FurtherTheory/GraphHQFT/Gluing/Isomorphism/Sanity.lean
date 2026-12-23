import Canon.FurtherTheory.GraphHQFT.Colouring.Sanity
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExchangedTori
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoOrientation
import Canon.Lemmas.FurtherTheory.GraphHQFT.OtherBoxes
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainIso
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack
import Canon.Lemmas.TensorCat.QuantumTraceScale

/-!
# Tests for isomorphisms of coloured `G`-graphs

* Homeomorphisms of X-cobordisms are isomorphisms of graphs without strata, among them one that
  exchanges two tori.  The round loop with a constant map is not isomorphic to one whose meridian
  goes to a loop that is not null-homotopic.
* A graph is isomorphic to the one with the same strata in flatter boxes, in which the arcs are run
  through at another speed.  Isomorphisms have inverses and composites.
* A scalar on all colours is an automorphism of a coloured round loop.  Two colourings of it with
  the same colours need not be isomorphic.
* An isomorphism carries base points to base points and the ends of an arc to those of its image.
  It preserves the orientation of the incoming surface.  Its diffeomorphism determines it.
* It gives bijections between the tracks of a stratum and those of its image, which are compatible
  with detours and with the arcs on a coupon.  The images of detours have the same elements.
* Every track is its own image under the identity.  The isomorphisms of two colourings over the
  identity are the strong isomorphisms.
* The isomorphisms of colours are determined by those along one track of each arc, and so are the
  morphisms of the coupons.
-/

namespace FurtherTheory.GraphHQFT.IsomorphismSanity

open CategoryTheory MonoidalCategory TensorCat GGraph HQFT ColouringSanity
open Manifold.ProdOverHalfSpace (toProd)
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff Topology

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

/-- **Example.**  The homeomorphisms of X-cobordisms are isomorphisms of graphs without strata. -/
theorem exists_iso_ofXCobordism {W V : XCobordism.{0} X x 2} (F : W.XHomeomorph V) :
    ∃ f : (GGraph.ofXCobordism W).Iso (.ofXCobordism V), f.toDiffeomorph = F.toDiffeomorph := by
  refine exists_iso (P := .ofXCobordism W) (Q := .ofXCobordism V) (RibbonGraph.support_empty _)
    (RibbonGraph.support_empty _) F.toDiffeomorph F.isPreserving ?_ ?_
  · refine (Set.image_union _ _ _).trans (congrArg₂ _ ?_ ?_)
    · refine (Set.image_image _ _ _).trans ((Set.image_congr fun m _ => F.incl₀_comp m).trans ?_)
      exact (Set.image_image _ _ _).symm.trans (congrArg _ F.base₀.image_basepoints)
    · refine (Set.image_image _ _ _).trans ((Set.image_congr fun m _ => F.incl₁_comp m).trans ?_)
      exact (Set.image_image _ _ _).symm.trans (congrArg _ F.base₁.image_basepoints)
  · exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext F.charMap_comp))

/-- **Example.**  The cylinder over two tori has an isomorphism that exchanges them. -/
theorem exists_iso_exchange : ∃ f : (GGraph.ofXCobordism (tori x).cylinderCobordism).Iso
    (.ofXCobordism (tori x).cylinderCobordism), ∀ w, f.toDiffeomorph w ≠ w := by
  obtain ⟨f, hf⟩ := exists_iso_ofXCobordism (XManifold.cylinderMap (exchange x))
  refine ⟨f, hf ▸ fun (w : InstantonFloer.OrientedCylinder.Space 2 (tori x).M) h => ?_⟩
  have h : Sum.swap (toProd w).2 = (toProd w).2 := congrArg
    (fun w : InstantonFloer.OrientedCylinder.Space 2 (tori x).M => (toProd w).2) h
  generalize (toProd w).2 = m at h
  obtain m | m := m <;> cases h

/-- **Example.**  The boxes round the strata do not matter: the arcs may be run through at another
speed `g`, and the boxes be half as high. -/
theorem exists_iso_speed (P : GGraph X x) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t) (he : ∀ b, ∀ᶠ t in 𝓝 (level b), g t = t) :
    ∃ (Q : GGraph X x) (f : P.Iso Q), ∀ r p z, Q.graph.rise (.inl (f.arc r)) p z =
      f.toDiffeomorph (P.graph.rise (.inl r) (p.1, g p.2) (z / 2)) := by
  obtain ⟨f, hf, hr⟩ := P.exists_iso_rebox ⟨hg, hd, he⟩
  exact ⟨_, f, fun r p z => (congrArg (fun r => (P.rebox ⟨hg, hd, he⟩).graph.rise (.inl r) p z)
    (hr r)).trans (hf _).symm⟩

/-- Isomorphisms have inverses and composites. -/
theorem exists_symm_trans {R : GGraph X x} (f : P.Iso Q) (g : Q.Iso R) :
    (∃ h : Q.Iso P, ∀ w, h.toDiffeomorph (f.toDiffeomorph w) = w) ∧
      ∃ h : P.Iso R, ∀ w, h.toDiffeomorph w = g.toDiffeomorph (f.toDiffeomorph w) :=
  ⟨⟨f.symm, f.toDiffeomorph.symm_apply_apply⟩, f.trans g, fun _ => rfl⟩

/-- Every detour is the image of one. -/
theorem exists_detour (f : P.Iso Q) {q q' : Q.Point} (β' : Q.Detour q q') :
    ∃ (p p' : P.Point) (β : P.Detour p p'), f.MapsDetour β β' := by
  obtain ⟨p, hp⟩ := f.exists_point' q
  obtain ⟨p', hp'⟩ := f.exists_point' q'
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β'
  refine ⟨p, p', .mk ((δ.map f.symmCompl.continuous).cast ?_ ?_), _, δ, rfl, rfl, fun s =>
    (congrArg Subtype.val (f.mapCompl_symmCompl (δ s))).symm⟩
  · rw [hp, f.symmCompl_mapCompl]
  · rw [hp', f.symmCompl_mapCompl]

/-- All detours of the round loop with a constant map have the element `1`. -/
theorem elem_loopGraph_refl {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    {p q : (loopGraph (.refl x)).Point} (β : (loopGraph (.refl x)).Detour p q) :
    elem φ β = 1 := by
  let g : (loopGraph (Path.refl x)).mapClass.Rep :=
    ⟨⟨roundLoop.toTarget (.refl x), roundLoop.toTarget_eq (.refl x)⟩, rfl⟩
  have hg : ∀ w, g.1.1 w = x := by
    intro w
    obtain ⟨t, ht⟩ := roundLoop.isQuotientMap_expMap.surjective (roundLoop.turn w)
    change roundLoop.circleMap (.refl x) (roundLoop.turn w) = x
    rw [← ht]
    exact roundLoop.circleMap_exp (.refl x) t
  rw [elem_eq_of_rep φ g β]
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  have h : (β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 q.1 q.2).symm = .refl x :=
    Path.ext (funext fun t => hg (β t))
  exact (congrArg (fun γ => φ (.op (FundamentalGroup.fromPath (.mk γ)))) h).trans (map_one φ)

/-- **Non-example.**  The round loop in the 3-sphere with a constant map is not isomorphic to the
one whose meridian goes to `p`, if `p` is not null-homotopic. -/
theorem isEmpty_iso_loopGraph {p : Path x x} (hp : ¬ p.Homotopic (.refl x)) :
    IsEmpty ((loopGraph (.refl x)).Iso (loopGraph p)) := by
  refine ⟨fun f => hp ?_⟩
  obtain ⟨_, _, β, h⟩ := exists_detour f (q := ⟨roundLoop.copy (.inl roundLoop.arc), .inr rfl⟩)
    (q' := ⟨roundLoop.copy (.inl roundLoop.arc), .inr rfl⟩)
    (((Path.Homotopic.Quotient.refl _).trans (.mk (roundLoop.meridian roundLoop.arc))).trans
      (.symm (.refl _)))
  have h := (degree_loopGraph (.refl _) p).symm.trans
    ((f.elem_eq_of_mapsDetour (.refl _) h).trans (elem_loopGraph_refl _ β))
  exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (MulOpposite.op_injective h))

/-- Base points go to base points. -/
theorem exists_point (f : P.Iso Q) (p : P.Point) :
    ∃ q : Q.Point, (q.1 : Q.space.W) = f.toDiffeomorph p.1 :=
  (f.exists_point p).imp fun _ h => congrArg Subtype.val h

/-- The beginning and the end of an arc go to the beginning and the end of its image. -/
theorem map_end (f : P.Iso Q) (r : Fin P.graph.arcs) (b : Bool) :
    f.toDiffeomorph (P.graph.arc r (1 / 2, level b, 0)) =
      Q.graph.arc (f.arc r) (1 / 2, level b, 0) :=
  f.map_end r b

/-- The diffeomorphism determines the images of the arcs and coupons. -/
theorem toDiffeomorph_injective : Function.Injective (Iso.toDiffeomorph : P.Iso Q → _) := by
  intro f f' hf
  have hm : ∀ (g : P.Iso Q) e, g.toDiffeomorph (P.graph.thick e (1 / 2, 1 / 2, 0)) ∈
      Q.graph.thick (e.map g.arc g.coupon) '' box := by
    rintro g (r | c)
    · obtain ⟨p, ⟨hp, hp'⟩, h⟩ := (g.image_face (.inl r)).subset
        ⟨_, ⟨(1 / 2, 1 / 2), ⟨rfl, by norm_num⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨Eq.symm hp ▸ by norm_num, hp', by norm_num⟩, h⟩
    · obtain ⟨p, ⟨hp, hp'⟩, h⟩ := (g.image_face (.inr c)).subset
        ⟨_, ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨hp, hp', by norm_num⟩, h⟩
  have ha : f.arc = f'.arc := Equiv.ext fun r => by
    by_contra h
    exact Set.disjoint_left.1 (Q.graph.arc_disjoint _ _ h) (hm f (.inl r)) (hf ▸ hm f' (.inl r))
  have hc : f.coupon = f'.coupon := Equiv.ext fun c => by
    by_contra h
    exact Set.disjoint_left.1 (Q.graph.coupon_disjoint _ _ h) (hm f (.inr c))
      (hf ▸ hm f' (.inr c))
  cases f
  cases f'
  simp_all

/-- On the incoming surfaces an isomorphism preserves the orientation. -/
theorem isPreserving (f : P.Iso Q) (g : P.space.base₀.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Q.space.base₀.M)
    (hg : ∀ m, Q.space.incl₀ (g m) = f.toDiffeomorph (P.space.incl₀ m)) :
    P.space.base₀.orientation.IsPreserving Q.space.base₀.orientation g :=
  f.isPreserving_of_incl₀ g hg

/-- The images of tracks: a bijection between the tracks of a stratum and those of its image. -/
theorem exists_equiv_track (f : P.Iso Q) {p : P.Point} {q : Q.Point}
    (hpq : (q.1 : Q.space.W) = f.toDiffeomorph p.1) (e : P.graph.Stratum) :
    ∃ E : P.Track p e ≃ Q.Track q (e.map f.arc f.coupon), ∀ γ γ', f.MapsTrack γ γ' ↔ E γ = γ' :=
  f.exists_equiv_track (Subtype.ext hpq) e

/-- The image of a detour followed by a track is the composite of their images. -/
theorem mapsTrack_trans (f : P.Iso Q) {p p' : P.Point} {q q' : Q.Point} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} {β : P.Detour p' p} {β' : Q.Detour q' q} (hβ : f.MapsDetour β β')
    {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') :
    f.MapsTrack (p := p') (q := q') (β.trans γ) (β'.trans γ') :=
  f.mapsTrack_of_mapsDetour hβ h

/-- The arcs on a coupon along the image of a track have the images of their tracks. -/
theorem mapsTrack_leg (f : P.Iso Q) {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons}
    {γ : P.Track p (.inr c)} {γ' : Q.Track q (.inr (f.coupon c))} (h : f.MapsTrack γ γ')
    (top : Bool) (i : Fin (Q.graph.legs (f.coupon c) top).length) :
    f.MapsTrack (leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top))))
      (leg γ' top i) :=
  f.mapsTrack_leg h top i

/-- The image of a detour has the same element. -/
theorem elem_eq {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) (f : P.Iso Q)
    {p p' : P.Point} {q q' : Q.Point} {β : P.Detour p p'} {β' : Q.Detour q q'}
    (h : f.MapsDetour β β') : elem φ β' = elem φ β :=
  f.elem_eq_of_mapsDetour φ h

/-- Every track is its own image under the identity, and has no other one. -/
theorem exists_refl (P : GGraph X x) : ∃ f : P.Iso P, (∀ w, f.toDiffeomorph w = w) ∧
    ∀ {p : P.Point} {e : P.graph.Stratum} {γ γ' : P.Track p e}, f.MapsTrack γ γ' ↔ γ' = γ :=
  ⟨.refl P, fun _ => rfl, GGraph.Iso.mapsTrack_refl_iff⟩

section Coloured

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem comp_smulIso {a : k} (ha : a ≠ 0) {V W : C} (f : V ⟶ W) :
    f ≫ (smulIso a ha (.refl W)).hom = (smulIso a ha (.refl V)).hom ≫ f := by
  simp [smulIso]

/-- **Example.**  A scalar on all colours is an automorphism of a coloured round loop. -/
theorem exists_scalar {p : Path x x} (u : Colouring S φ (loopGraph p)) {a : k} (ha : a ≠ 0) :
    ∃ F : ColouredXGraph.Iso (S := S) (φ := φ) ⟨_, u⟩ ⟨_, u⟩, F.toGraphIso = .refl (loopGraph p) ∧
      ∀ {q : (loopGraph p).Point} {r : Fin (loopGraph p).graph.arcs}
        (γ : (loopGraph p).Track q (.inl r)) hr h,
        (F.colourIso hr γ γ h).hom = a • 𝟙 (u.colour γ) := by
  let s (V : C) := smulIso a ha (.refl V)
  have hE : ∀ {q : (loopGraph p).Point} {c : Fin (loopGraph p).graph.coupons}
      (γ : (loopGraph p).Track q (.inr c)) top, (tensorIso (𝟭 C) rfl fun i =>
        signedIso (𝟭 C) (s (u.colour (leg γ top i))) rfl :
          u.base γ top ≅ u.base γ top).hom = (s _).hom := by
    intro q c γ top
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases top
    exacts [(cancel_mono (ρ_ _).hom).1 ((tensorIso_one (𝟭 C) fun _ => s (u.colour
      (leg γ false (0 : Fin 1)))).trans (comp_smulIso ha (ρ_ _).hom)),
      (cancel_mono (ρ_ _).hom).1 ((tensorIso_one (𝟭 C) fun _ => s (u.colour
      (leg γ true (0 : Fin 1)))).trans (comp_smulIso ha (ρ_ _).hom))]
  obtain ⟨F, h, hF⟩ := exists_iso_of_natural (u := u) (v := u) (fun γ => s (u.colour γ))
    (fun β γ γ' hγ b hb => by ext; simp [s, smulIso, S.map_smul]) fun γ =>
      (congrArg (u.hom γ ≫ ·) (hE γ true)).trans ((comp_smulIso ha _).trans
        (congrArg (· ≫ u.hom γ) (hE γ false)).symm)
  exact ⟨F, h, fun γ hr h => congrArg Iso.hom (hF γ hr h)⟩

/-- The isomorphisms over the identity are the strong isomorphisms: natural isomorphisms of the
colours of all tracks that agree with the morphisms of the coupons. -/
theorem exists_iso_refl_iff (u v : Colouring S φ P) :
    (∃ F : ColouredXGraph.Iso (S := S) (φ := φ) ⟨P, u⟩ ⟨P, v⟩, F.toGraphIso = .refl P) ↔
      ∃ w : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
          u.colour γ ≅ v.colour γ,
        (∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour q p) (γ : P.Track p (.inl r))
          (γ' : P.Track q (.inl r)) (hγ : β.trans γ = γ') (b : G) (hb : elem φ β = b),
          u.iso β γ γ' hγ b hb ≪≫ (S.action.F b).mapIso (w γ) = w γ' ≪≫ v.iso β γ γ' hγ b hb) ∧
        ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
          let E (top : Bool) : u.base γ top ≅ v.base γ top :=
            tensorIso (𝟭 C) rfl fun i => signedIso (𝟭 C) (w (leg γ top i)) rfl
          u.hom γ ≫ (E true).hom = (E false).hom ≫ v.hom γ :=
  FurtherTheory.GraphHQFT.exists_iso_refl_iff u v

/-- Two isomorphisms over one isomorphism of `G`-graphs agree if they agree along one track of
each arc. -/
theorem colourIso_eq {P Q : ColouredXGraph S φ} (F F' : P.Iso Q) (hF : F.toGraphIso = F'.toGraphIso)
    {p p' : P.Point} {q q' : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    {γ : P.Track p (.inl r)} {γ' : Q.Track q (.inl r')} (hr hr' h h')
    (H : F.colourIso hr γ γ' h = F'.colourIso hr' γ γ' h') {ρ : P.Track p' (.inl r)}
    {ρ' : Q.Track q' (.inl r')} (k k') : F.colourIso hr ρ ρ' k = F'.colourIso hr' ρ ρ' k' :=
  F.colourIso_eq F' hF hr hr' h h' H k k'

/-- The morphisms of the coupons of the one graph and the isomorphism determine those of the
other. -/
theorem colouring_eq {P : ColouredXGraph S φ} {u : Precolouring S φ Q} {m m' h h'}
    (F : P.Iso ⟨Q, { u with hom := m, hom_natural := h }⟩)
    (F' : P.Iso ⟨Q, { u with hom := m', hom_natural := h' }⟩) (hF : F.toGraphIso = F'.toGraphIso)
    (H : ∀ {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
      (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r')) hr hr' k k',
        F.colourIso hr γ γ' k = F'.colourIso hr' γ γ' k') :
    ({ u with hom := m, hom_natural := h } : Colouring S φ Q) =
      { u with hom := m', hom_natural := h' } :=
  F.colouring_eq F' hF H

/-- A coupon whose morphism vanishes goes to one whose morphism vanishes, and no other does. -/
theorem hom_eq_zero_iff {P Q : ColouredXGraph S φ} (F : P.Iso Q) {p : P.Point} {q : Q.Point}
    {c : Fin P.graph.coupons} {γ : P.Track p (.inr c)} {γ' : Q.Track q (.inr (F.coupon c))}
    (h : F.MapsTrack γ γ') : P.colouring.hom γ = 0 ↔ Q.colouring.hom γ' = 0 :=
  F.hom_eq_zero_iff h

/-- Two colourings of the round loop are not isomorphic if the morphism of the coupon vanishes in
the one and not in the other. -/
theorem isEmpty_iso_of_eq_zero {p : Path x x} {u v : Colouring S φ (loopGraph p)}
    (hu : ∀ {q} {c : Fin 1} (γ : (loopGraph p).Track q (.inr c)), u.hom γ = 0) {q} {c : Fin 1}
    (σ : (loopGraph p).Track q (.inr c)) (hv : v.hom σ ≠ 0) :
    IsEmpty (ColouredXGraph.Iso (S := S) (φ := φ) ⟨loopGraph p, u⟩ ⟨loopGraph p, v⟩) := by
  refine ⟨fun F => hv ?_⟩
  obtain ⟨c, rfl⟩ := F.coupon.surjective c
  obtain ⟨p₀, hp₀⟩ := F.exists_point' q
  obtain ⟨E, hE⟩ := F.exists_equiv_track hp₀ (.inr c)
  obtain ⟨γ, rfl⟩ := E.surjective σ
  exact (F.hom_eq_zero_iff ((hE γ _).2 rfl)).1 (hu γ)

/-- **Non-example.**  The colour of the round loop does not determine its colourings. -/
theorem exists_isEmpty_iso (h : 𝟙 (𝟙_ C) ≠ 0) : ∃ u v : Colouring S φ (loopGraph (.refl x)),
    u.toPrecolouring = v.toPrecolouring ∧
      IsEmpty (ColouredXGraph.Iso (S := S) (φ := φ) ⟨_, u⟩ ⟨_, v⟩) := by
  have h₁ : S.grading.component (φ (FundamentalGroup.Concat.mk (.refl x))) (𝟙_ C) :=
    (map_one φ : φ (FundamentalGroup.Concat.mk (.refl x)) = 1) ▸ S.grading.unit_mem
  obtain ⟨w, q, γ, ⟨e⟩⟩ := exists_colouring_loopGraph h₁
  have hw : ∀ {q'} {c : Fin (loopGraph (.refl x)).graph.coupons}
      (σ : (loopGraph (.refl x)).Track q' (.inr c)) top, Nonempty (w.base σ top ≅ 𝟙_ C) := by
    intro q' c σ top
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨γ', ⟨i⟩⟩ := base_loopGraph w.toPrecolouring σ top
    exact ⟨i ≪≫ w.iso (p := q') (q := q) (γ'.trans γ.symm) γ γ'
      (by rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]) 1 (elem_loopGraph_refl φ _) ≪≫
        S.action.unitIso.app _ ≪≫ e⟩
  choose s σ using fun c => (loopGraph (.refl x)).exists_track (.inr c)
  have hm : ∀ c, ∃ m : w.base (σ c).some false ⟶ w.base (σ c).some true, m ≠ 0 := fun c => by
    obtain ⟨i⟩ := hw (σ c).some false
    obtain ⟨j⟩ := hw (σ c).some true
    exact ⟨i.hom ≫ j.inv, fun h' => h (by simpa using congrArg (fun m => i.inv ≫ m ≫ j.hom) h')⟩
  choose m hm using hm
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := existsUnique_colouring w.toPrecolouring (fun c => (σ c).some) m
  obtain ⟨w, f, hf⟩ := v
  subst hv
  refine ⟨⟨_, fun _ => 0, fun β γ γ' hγ a ha => ?_⟩, ⟨_, f, hf⟩, rfl,
    isEmpty_iso_of_eq_zero (fun _ => rfl) (σ (0 : Fin 1)).some ?_⟩
  · simp
  · exact (eq_of_heq (hv' (0 : Fin 1))).trans_ne (hm _)

end Coloured

end FurtherTheory.GraphHQFT.IsomorphismSanity

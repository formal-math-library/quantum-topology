/-
Circles set beside every surface: a linear functor of the disoriented cobordism category.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# Circles beside surfaces

Further circles without marks are set beside both ends of every surface, with an annulus over each.
This respects gluing, products and the pictures of the local relations set beside products, so it is
a linear functor of the disoriented cobordism category: what holds between smoothings holds with
circles beside them.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSmoothing.addCircles`,
  `ClarkMorrisonWalker.DisorientedSurface.addCircles`.
* `ClarkMorrisonWalker.DisCob.addCirclesFunctor`: the functor.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum CategoryTheory

/-- A smoothing with further circles without marks beside it. -/
@[reducible] def DisorientedSmoothing.addCircles (S : DisorientedSmoothing) (C : Type) [Finite C] :
    DisorientedSmoothing where
  Circle := S.Circle ⊕ C
  Source := S.Source
  Sink := S.Sink
  interval := S.interval

namespace DisorientedSurface

variable {S T U M : DisorientedSmoothing} (C : Type) [Finite C]

/-- The region at a piece of boundary of a surface with annuli beside it. -/
def addCirclesRegionOf (Y : DisorientedSurface S T) :
    BoundaryPiece (S.addCircles C) (T.addCircles C) Y.Seam → Y.Region ⊕ C
  | inl (inl c) => inl (Y.regionOf (inl c))
  | inl (inr a) => inr a
  | inr (inl (inl c)) => inl (Y.regionOf (inr (inl c)))
  | inr (inl (inr a)) => inr a
  | inr (inr x) => inl (Y.regionOf (inr (inr x)))

/-- A piece of boundary of a surface, in the surface with annuli beside it. -/
def toAddCircles {Z : Type} :
    BoundaryPiece S T Z → BoundaryPiece (S.addCircles C) (T.addCircles C) Z :=
  Sum.map inl (Sum.map inl id)

theorem toAddCircles_injective {Z : Type} :
    Function.Injective (toAddCircles C (S := S) (T := T) (Z := Z)) := by
  rintro (c | c | x) (c' | c' | x') h <;> cases h <;> rfl

/-- A surface with an annulus over each further circle. -/
def addCircles (Y : DisorientedSurface S T) :
    DisorientedSurface (S.addCircles C) (T.addCircles C) where
  Seam := Y.Seam
  Region := Y.Region ⊕ C
  seamOf := Y.seamOf
  regionOf := addCirclesRegionOf C Y
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    exacts [congrArg inl (Y.regionOf_step _ _ (.inl ⟨x, rfl, rfl⟩)),
      congrArg inl (Y.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩))]
  euler := Sum.elim Y.euler fun _ => 0
  dots := Sum.elim Y.dots fun _ => 0
  seam_ends := Y.seam_ends
  exists_genus r := by
    rcases r with r | a
    · obtain ⟨g, hg⟩ := Y.exists_genus r
      refine ⟨g, hg.trans ?_⟩
      let e : {p // Y.regionOf p = r} ≃ {p // addCirclesRegionOf C Y p = inl r} :=
        Equiv.ofBijective (fun p => ⟨toAddCircles C p.1, by
            obtain ⟨c | c | x, rfl⟩ := p <;> rfl⟩)
          ⟨fun p q h => Subtype.ext (toAddCircles_injective C (congrArg Subtype.val h)), by
            rintro ⟨(c | a) | (c | a) | x, h⟩
            · exact ⟨⟨inl c, inl.inj h⟩, rfl⟩
            · cases h
            · exact ⟨⟨inr (inl c), inl.inj h⟩, rfl⟩
            · cases h
            · exact ⟨⟨inr (inr x), inl.inj h⟩, rfl⟩⟩
      refine congrArg (fun n : ℕ => (2 : ℤ) - 2 * (g : ℤ) - n) (Nat.card_congr (Quot.congr e
        fun p q => ⟨?_, ?_⟩))
      · rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
        · exact .inl ⟨x, congrArg (toAddCircles C) hp, congrArg (toAddCircles C) hq⟩
        · exact .inr ⟨x, congrArg (toAddCircles C) hp, congrArg (toAddCircles C) hq⟩
      · rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
        · exact .inl ⟨x, toAddCircles_injective C hp, toAddCircles_injective C hq⟩
        · exact .inr ⟨x, toAddCircles_injective C hp, toAddCircles_injective C hq⟩
    · refine ⟨0, ?_⟩
      let f : BoundaryCurveOf (S := S.addCircles C) (T := T.addCircles C) Y.seamOf
          (addCirclesRegionOf C Y) (inr a) → Bool :=
        Quot.lift (fun p => p.1.isLeft) fun p q h => by
          rcases h with ⟨x, hp, hq⟩ | ⟨x, hp, hq⟩ <;> rw [hp, hq] <;> rfl
      have hf : Function.Bijective f := by
        refine ⟨?_, fun b => ?_⟩
        · rintro ⟨⟨(c | a') | (c | a') | x, hp⟩⟩ ⟨⟨(c' | b') | (c' | b') | y, hq⟩⟩ h
          all_goals first
            | exact absurd hp (fun e => inl_ne_inr e)
            | exact absurd hq (fun e => inl_ne_inr e)
            | exact Bool.noConfusion h
            | (cases hp; cases hq; rfl)
        · cases b
          exacts [⟨Quot.mk _ ⟨inr (inl (inr a)), rfl⟩, rfl⟩, ⟨Quot.mk _ ⟨inl (inr a), rfl⟩, rfl⟩]
      show (0 : ℤ) = _
      rw [Nat.card_eq_of_bijective f hf]
      simp

variable {C}

/-- Homeomorphic surfaces stay homeomorphic with annuli beside them. -/
theorem IsHomeomorphic.addCircles {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y') :
    (Y.addCircles C).IsHomeomorphic (Y'.addCircles C) := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  refine ⟨eZ, eR.sumCongr (Equiv.refl C), hz, ?_, ?_, ?_⟩
  · rintro ((c | a) | (c | a) | x)
    exacts [congrArg inl (hp (inl c)), rfl, congrArg inl (hp (inr (inl c))), rfl,
      congrArg inl (hp (inr (inr x)))]
  · rintro (r | a)
    exacts [he r, rfl]
  · rintro (r | a)
    exacts [hd r, rfl]

variable (C)

/-- A product with annuli beside it is a product. -/
theorem product_addCircles :
    ((product S).addCircles C).IsHomeomorphic (product (S.addCircles C)) := by
  let e : (S.Circle ⊕ S.Source × Bool) ⊕ C ≃ (S.Circle ⊕ C) ⊕ S.Source × Bool :=
    (Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)
  refine ⟨Equiv.refl _, e, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro ((c | a) | (c | a) | ⟨s | t, b⟩) <;> rfl
  · rintro ((c | x) | a) <;> rfl
  · rintro ((c | x) | a) <;> rfl

open scoped Classical in
/-- A sum over a fibre moved along a bijection. -/
theorem fiberSum_symm {α β γ A : Type*} [AddCommMonoid A] (e : β ≃ γ) (u : α → A) (φ : α → β)
    (x : γ) : fiberSum u φ (e.symm x) = fiberSum u (e ∘ φ) x := by
  unfold fiberSum
  exact finsum_congr fun a => if_congr e.eq_symm_apply rfl rfl

open scoped Classical in
/-- A sum over a fibre with annuli beside both pieces. -/
theorem fiberSum_annuli {α β Q A : Type*} [AddCommMonoid A] [Finite α] [Finite β] (u : α → A)
    (v : β → A) (p : α → Q) (q : β → Q) (x : Q ⊕ C) :
    fiberSum (Sum.elim (Sum.elim u fun _ : C => 0) (Sum.elim v fun _ : C => 0))
        (Sum.elim (Sum.map p id) (Sum.map q id)) x =
      Sum.elim (fiberSum (Sum.elim u v) (Sum.elim p q)) (fun _ => 0) x := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite C
  unfold fiberSum
  rw [finsum_eq_sum_of_fintype]
  rcases x with D | a <;> simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)
    (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)

omit [Finite C] in
open scoped Classical in
/-- A count over a fibre away from the annuli. -/
theorem fiberSum_inl {α Q : Type*} (p : α → Q) (x : Q ⊕ C) :
    fiberSum (fun _ => (1 : ℤ)) (fun y => inl (p y)) x =
      Sum.elim (fiberSum (fun _ => (1 : ℤ)) p) (fun _ => 0) x := by
  unfold fiberSum
  rcases x with D | a <;> simp

open scoped Classical in
/-- Gluing commutes with annuli beside the surfaces. -/
theorem comp_addCircles (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    ((f.addCircles C).comp (g.addCircles C)).IsHomeomorphic ((f.comp g).addCircles C) := by
  let fwd : Quot ((f.addCircles C).RegionJoined (g.addCircles C)) → Quot (f.RegionJoined g) ⊕ C :=
    Quot.lift (Sum.elim (Sum.map (fun r => Quot.mk _ (inl r)) id)
      (Sum.map (fun r => Quot.mk _ (inr r)) id)) (by
      rintro _ _ (⟨c | a, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      exacts [congrArg inl (Quot.sound (.inl ⟨c, rfl, rfl⟩)), rfl,
        congrArg inl (Quot.sound (.inr ⟨m, i, rfl, rfl⟩))])
  let bwd : Quot (f.RegionJoined g) ⊕ C → Quot ((f.addCircles C).RegionJoined (g.addCircles C)) :=
    Sum.elim (Quot.lift (fun r => Quot.mk _ (Sum.map inl inl r)) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      exacts [Quot.sound (.inl ⟨inl c, rfl, rfl⟩), Quot.sound (.inr ⟨m, i, rfl, rfl⟩)]))
      fun a => Quot.mk _ (inl (inr a))
  let eR : Quot ((f.addCircles C).RegionJoined (g.addCircles C)) ≃ Quot (f.RegionJoined g) ⊕ C :=
    { toFun := fwd
      invFun := bwd
      left_inv := Quot.ind fun r => by
        rcases r with (r | a) | (r | a)
        exacts [rfl, rfl, rfl, Quot.sound (.inl ⟨inr a, rfl, rfl⟩)]
      right_inv := by
        rintro (q | a)
        · induction q using Quot.ind with
          | mk r => rcases r with r | r <;> rfl
        · rfl }
  refine ⟨Equiv.refl _, eR, fun m => by rcases m with m | m <;> rfl, ?_, fun K => ?_, fun K => ?_⟩
  · rintro ((c | a) | (c | a) | ⟨z, i⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · induction z using Quot.ind with
      | mk z => rcases z with z | z <;> rfl
  · obtain ⟨x, rfl⟩ := eR.symm.surjective K
    refine (congrArg _ (eR.apply_symm_apply x)).trans ?_
    show Sum.elim (f.glueEuler g) (fun _ => 0) x =
      fiberSum (Sum.elim (Sum.elim f.euler fun _ => 0) (Sum.elim g.euler fun _ => 0))
          (Quot.mk _) (eR.symm x) -
        fiberSum (fun _ => (1 : ℤ)) ((f.addCircles C).middleRegion (g.addCircles C)) (eR.symm x)
    refine Eq.trans ?_ (congrArg₂ (· - ·)
      ((fiberSum_symm eR _ _ x).trans (fiberSum_annuli C f.euler g.euler
        (fun r => Quot.mk (f.RegionJoined g) (inl r))
        (fun r => Quot.mk (f.RegionJoined g) (inr r)) x))
      ((fiberSum_symm eR _ _ x).trans (fiberSum_inl C (f.middleRegion g) x))).symm
    rcases x with D | a
    · have e : Sum.elim (fun r => Quot.mk (f.RegionJoined g) (inl r))
          (fun r => Quot.mk (f.RegionJoined g) (inr r)) = Quot.mk _ :=
        funext fun r => by rcases r with r | r <;> rfl
      simp only [Sum.elim_inl, glueEuler, e]
    · rfl
  · obtain ⟨x, rfl⟩ := eR.symm.surjective K
    refine (congrArg _ (eR.apply_symm_apply x)).trans ?_
    show Sum.elim (fiberSum (Sum.elim f.dots g.dots) (Quot.mk (f.RegionJoined g))) (fun _ => 0) x =
      fiberSum (Sum.elim (Sum.elim f.dots fun _ => 0) (Sum.elim g.dots fun _ => 0))
          (Quot.mk _) (eR.symm x)
    refine Eq.trans ?_ ((fiberSum_symm eR _ _ x).trans (fiberSum_annuli C f.dots g.dots
      (fun r => Quot.mk (f.RegionJoined g) (inl r))
      (fun r => Quot.mk (f.RegionJoined g) (inr r)) x)).symm
    rcases x with D | a
    · exact congrArg (fun φ => fiberSum (Sum.elim f.dots g.dots) φ D)
        (funext fun r => by rcases r with r | r <;> rfl)
    · rfl

/-- The circles beside the rest of the curves and the boundary of a picture, moved to the rest. -/
def insertIso (T M : DisorientedSmoothing) :
    SmoothingIso ((T.addCircles C).disjointUnion M) ((T.disjointUnion M).addCircles C) where
  circle := (Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
    (Equiv.sumAssoc _ _ _).symm)
  source := Equiv.refl _
  sink := Equiv.refl _
  interval_source s b := by
    rcases s with s | s <;> rfl

/-- A picture beside a product, with annuli beside it, is the picture beside the larger product. -/
theorem insertPicture_addCircles (P : DisorientedSurface M DisorientedSmoothing.empty)
    (T : DisorientedSmoothing) :
    ((P.insertPicture T).addCircles C).IsHomeomorphic
      ((P.insertPicture (T.addCircles C)).carry (insertIso C T M)
        (SmoothingIso.refl (T.addCircles C))) := by
  let e : ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region) ⊕ C ≃
      ((T.Circle ⊕ C) ⊕ T.Source × Bool) ⊕ P.Region :=
    { toFun := Sum.elim (Sum.elim (inl ∘ Sum.map inl id) inr) fun a => inl (inl (inr a))
      invFun := Sum.elim (Sum.elim (Sum.elim (fun c => inl (inl (inl c))) inr)
        fun x => inl (inl (inr x))) fun r => inl (inr r)
      left_inv := by rintro (((c | x) | r) | a) <;> rfl
      right_inv := by rintro (((c | a) | x) | r) <;> rfl }
  refine ⟨Equiv.refl _, e, ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | (s | t)) <;> rfl
  · rintro (((c | c) | a) | (c | a) | ⟨⟨s | t⟩ | z, b⟩) <;> rfl
  · rintro (((c | x) | r) | a) <;> rfl
  · rintro (((c | x) | r) | a) <;> rfl

end DisorientedSurface

namespace DisCob

variable (R : Type) [CommRing R] (ω : Rˣ) (C : Type) [Finite C]

/-- Circles beside cobordisms. -/
def addCirclesBase : DisorientedSmoothing ⥤ DisCob R ω where
  obj S := of (S.addCircles C)
  map := Quotient.lift (fun Y => ofSurface (Y.addCircles C)) fun _ _ h =>
    congrArg ofCobordism (Quotient.sound h.addCircles)
  map_id S := (congrArg ofCobordism (Quotient.sound
    (DisorientedSurface.product_addCircles (S := S) C))).trans ofSurface_product
  map_comp f g := Quotient.inductionOn₂ f g fun X Y =>
    (SplitSlide.ofSurface_comp (R := R) (ω := ω)
      (DisorientedSurface.comp_addCircles C X Y)).symm

variable {R}

/-- Circles beside a combination set beside a product, up to the isomorphism of the ends. -/
theorem addCirclesBase_glueRelation (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (q : DisorientedSurface M DisorientedSmoothing.empty →₀ R) :
    (Free.lift R (addCirclesBase R ω C)).map (glueRelation T ⟨M, q⟩) =
      ofSurface ((DisorientedSurface.product _).carry (DisorientedSurface.insertIso C T M)
          (SmoothingIso.refl _)) ≫
        (classFunctor R ω).map (glueRelation (T.addCircles C) ⟨M, q⟩) := by
  have : Functor.Linear R (classFunctor R ω) := ⟨fun f r => rfl⟩
  induction q using Finsupp.induction_linear with
  | zero =>
    rw [show glueRelation T ⟨M, 0⟩ = (0 : Free.of R (T.disjointUnion M) ⟶ Free.of R T) from
        Finsupp.mapDomain_zero,
      show glueRelation (T.addCircles C) ⟨M, 0⟩ =
          (0 : Free.of R ((T.addCircles C).disjointUnion M) ⟶ Free.of R (T.addCircles C)) from
        Finsupp.mapDomain_zero]
    erw [Functor.map_zero, Functor.map_zero, Limits.comp_zero]
    rfl
  | add x y hx hy =>
    rw [show glueRelation T ⟨M, x + y⟩ = glueRelation T ⟨M, x⟩ + glueRelation T ⟨M, y⟩ from
        Finsupp.mapDomain_add,
      show glueRelation (T.addCircles C) ⟨M, x + y⟩ =
          glueRelation (T.addCircles C) ⟨M, x⟩ + glueRelation (T.addCircles C) ⟨M, y⟩ from
        Finsupp.mapDomain_add, Functor.map_add, Functor.map_add]
    exact (congrArg₂ (· + ·) hx hy).trans (Preadditive.comp_add _ _ _ _ _ _).symm
  | single P r =>
    rw [show glueRelation T ⟨M, Finsupp.single P r⟩ = r • (Finsupp.single
          (DisorientedCobordism.mk (P.insertPicture T)) 1 : Free.of R _ ⟶ Free.of R T) from
        Finsupp.mapDomain_single.trans (Finsupp.smul_single_one _ r).symm,
      show glueRelation (T.addCircles C) ⟨M, Finsupp.single P r⟩ = r • (Finsupp.single
          (DisorientedCobordism.mk (P.insertPicture (T.addCircles C))) 1 :
          Free.of R _ ⟶ Free.of R (T.addCircles C)) from
        Finsupp.mapDomain_single.trans (Finsupp.smul_single_one _ r).symm]
    erw [Functor.map_smul (Free.lift R (addCirclesBase R ω C)), Functor.map_smul (classFunctor R ω),
      Linear.comp_smul]
    refine congrArg (r • ·) (((Free.lift_map_single R (addCirclesBase R ω C)
      (DisorientedCobordism.mk (P.insertPicture T)) 1).trans (one_smul R _)).trans ?_)
    exact (congrArg ofCobordism (Quotient.sound
        (DisorientedSurface.insertPicture_addCircles C P T) :
        DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans
        (Eq.symm (SplitSlide.ofSurface_comp
          (((DisorientedSurface.IsHomeomorphic.rfl' _).comp
            (DisorientedSurface.carry_refl _).symm).trans
          ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
            ((DisorientedSurface.isHomeomorphic_product_comp _).carry _ _)))))

/-- With circles beside them the relations still vanish. -/
theorem addCirclesBase_eq_zero {X Y : Free R DisorientedSmoothing} {z : X ⟶ Y}
    (hz : z ∈ relationSpan (localRelations R ω) X Y) :
    (Free.lift R (addCirclesBase R ω C)).map z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact Functor.map_zero _ _ _
  | add x y _ _ hx hy => rw [Functor.map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Functor.map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨⟨M, q⟩, hr, T, f, g, rfl⟩ := hz
    have h0 : (classFunctor R ω).map (glueRelation (T.addCircles C) ⟨M, q⟩) = 0 := by
      rw [← Functor.map_zero (classFunctor R ω)]
      apply CategoryTheory.Quotient.sound
      show _ - 0 ∈ _
      rw [sub_zero]
      exact Submodule.subset_span ⟨_, hr, T.addCircles C, 𝟙 _, 𝟙 _, by simp⟩
    rw [Functor.map_comp, Functor.map_comp, addCirclesBase_glueRelation]
    erw [h0]
    erw [Limits.comp_zero]
    erw [Limits.zero_comp]
    erw [Limits.comp_zero]

variable (R)

/-- **Circles beside every surface**, as a functor of the disoriented cobordism category. -/
def addCirclesFunctor : DisCob R ω ⥤ DisCob R ω :=
  CategoryTheory.Quotient.lift _ (Free.lift R (addCirclesBase R ω C)) fun _ _ _ _ h =>
    sub_eq_zero.1 ((Functor.map_sub _).symm.trans (addCirclesBase_eq_zero ω C h))

instance : (addCirclesFunctor R ω C).Additive where
  map_add {X Y f g} := by
    have : (classFunctor R ω).Full := CategoryTheory.Quotient.full_functor _
    obtain ⟨f, rfl⟩ := (classFunctor R ω).map_surjective f
    obtain ⟨g, rfl⟩ := (classFunctor R ω).map_surjective g
    exact (congrArg (addCirclesFunctor R ω C).map (Functor.map_add (classFunctor R ω)).symm).trans
      (Functor.map_add (Free.lift R (addCirclesBase R ω C)))

instance : Functor.Linear R (addCirclesFunctor R ω C) where
  map_smul {X Y} f r := by
    have : (classFunctor R ω).Full := CategoryTheory.Quotient.full_functor _
    obtain ⟨f, rfl⟩ := (classFunctor R ω).map_surjective f
    exact Functor.map_smul (F := Free.lift R (addCirclesBase R ω C)) r f

variable {R ω C}

/-- On the class of a surface the functor is the class of the surface with annuli beside it. -/
theorem addCirclesFunctor_ofSurface {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    (addCirclesFunctor R ω C).map (ofSurface Y) = ofSurface (Y.addCircles C) :=
  (Free.lift_map_single R (addCirclesBase R ω C) (DisorientedCobordism.mk Y) 1).trans
    (one_smul R _)

end DisCob

end ClarkMorrisonWalker

end

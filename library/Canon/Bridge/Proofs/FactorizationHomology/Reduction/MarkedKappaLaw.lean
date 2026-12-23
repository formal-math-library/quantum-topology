/-
The shift of discs in two layers is the shifts of the layers in turn.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKappa

/-!
# The composition law of the shift on the plane without its origin

Let discs `x` and `y` be glued in two layers of the plane without its origin to discs `z`, so that
attaching `z` is attaching the two in turn, compatibly with isotopies, and is attaching a product
when both layers lie in the slit at zero. The shift of `z` is then the shift of the first layer
followed by that of the second: every union of discs is isotopic to one in that slit, and there it
is the law of products.

* `FactorizationHomology.Bridge.exists_path_to_slit`: the isotopy into the slit.
* `FactorizationHomology.Bridge.LayerSplit`: discs in two layers.
* `MarkedShift.kappa_layers`: the law.
* `FactorizationHomology.Bridge.slitTurn`, `RoundAttachments.hasTurns_of_layerSplit`: the turns
  of the layers from those of one disc.
-/

universe uA uE uM uT w' w

open CategoryTheory Set
open scoped Real unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface DiskFunctor DiskFunctor.SliceCocone

/-- A union of discs of the plane without its origin is isotopic to one in the slit at zero. -/
theorem exists_path_to_slit {D : Surface.{w} false} (hD : D.IsDiskUnion false)
    (f : D ⟶ puncturedPlane) :
    ∃ a : D ⟶ Surface.plane false, Nonempty (Path f (a ≫ slitHom 0)) := by
  let c := (nonempty_diskCover hD).some
  obtain ⟨θ, ρ, hρ, -, hθ⟩ := exists_slit (ι := Unit) (fun _ => c) (fun _ => f) ∅
  have hr : 0 < ρ / (π / 2) := div_pos hρ Real.pi_div_two_pos
  obtain ⟨a, ha⟩ := exists_comp_eq_of_range_subset (slitHom.{w} θ) (c.shrinkHom hr ≫ f) (by
    rintro _ ⟨x, rfl⟩
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    have h := c.range_shrinkHom_subset hr (mem_range_self x)
    rw [div_mul_cancel₀ _ Real.pi_div_two_pos.ne'] at h
    exact hθ () h)
  exact ⟨a, ⟨(pathPostcomp (Surface.continuous_comp false) (c.shrinkPath hr) f
    (Category.id_comp f) ha.symm).trans
      (pathPrecomp (Surface.continuous_comp false) a (slitPath θ 0) rfl rfl)⟩⟩

variable {A : Type uA} [Category.{w} A] {E : Type uE} [Category.{w} E] {M : Type uM}
  [Category.{w} M] {d : AttachmentPair A E M}
  {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  (R : RoundAttachments d F)
  {U V K : {D : Surface.{w + 1} false // D.IsDiskUnion false}}

/-- Discs glued in two layers: attaching them is attaching the layers in turn, the first one
first to the first category and last to the second, and in the slit at zero it is attaching a
product. -/
structure LayerSplit (x : F.obj U) (y : F.obj V) (z : F.obj K) where
  /-- The gluing of the layers. -/
  glue : (U.1 ⟶ puncturedPlane.{w + 1}) → (V.1 ⟶ puncturedPlane) → (K.1 ⟶ puncturedPlane)
  continuous_glue : Continuous fun q : (U.1 ⟶ puncturedPlane) × (V.1 ⟶ puncturedPlane) =>
    glue q.1 q.2
  /-- Attaching to the first category in turn. -/
  outSplit : ∀ u v (P : E), ((R.out.cocone.leg K (glue u v)).obj z).obj P ≅
    ((R.out.cocone.leg V v).obj y).obj (((R.out.cocone.leg U u).obj x).obj P)
  /-- Attaching to the second category in turn. -/
  intoSplit : ∀ u v (m : M), ((R.into.cocone.leg K (glue u v)).obj z).obj m ≅
    ((R.into.cocone.leg U u).obj x).obj (((R.into.cocone.leg V v).obj y).obj m)
  out_move : ∀ {u u' : U.1 ⟶ puncturedPlane} {v v' : V.1 ⟶ puncturedPlane} (γ : Path u u')
    (δ : Path v v') (P : E),
    ((R.out.action.move K ((γ.prod δ).map continuous_glue)).app z).app P ≫
        (outSplit u' v' P).hom =
      (outSplit u v P).hom ≫
        ((R.out.cocone.leg V v).obj y).map (((R.out.action.move U γ).app x).app P) ≫
          ((R.out.action.move V δ).app y).app _
  into_move : ∀ {u u' : U.1 ⟶ puncturedPlane} {v v' : V.1 ⟶ puncturedPlane} (γ : Path u u')
    (δ : Path v v') (m : M),
    ((R.into.action.move K ((γ.prod δ).map continuous_glue)).app z).app m ≫
        (intoSplit u' v' m).hom =
      (intoSplit u v m).hom ≫
        ((R.into.cocone.leg U u).obj x).map (((R.into.action.move V δ).app y).app m) ≫
          ((R.into.action.move U γ).app x).app _
  exists_slit : ∀ (a : U.1 ⟶ Surface.plane false) (b : V.1 ⟶ Surface.plane false),
    ∃ (c : K.1 ⟶ Surface.plane false)
      (hc : c ≫ slitHom 0 = glue (a ≫ slitHom 0) (b ≫ slitHom 0))
      (β : R.disc.obj (((F.map K planeDisks).obj ⟨c⟩).obj z) ≅
        (d.mul.obj (R.disc.obj (((F.map U planeDisks).obj ⟨a⟩).obj x))).obj
          (R.disc.obj (((F.map V planeDisks).obj ⟨b⟩).obj y))),
      (∀ P, (outSplit _ _ P).hom ≫
          (discOutIso d (u := b) rfl R.disc y R.out R.outIso _).hom ≫
            (d.out.obj _).map (discOutIso d (u := a) rfl R.disc x R.out R.outIso P).hom =
        (splitOutIso d hc R.disc z β R.out R.outIso P).hom) ∧
      ∀ m, (intoSplit _ _ m).hom ≫
          (discIntoIso d (u := a) rfl R.disc x R.into R.intoIso _).hom ≫
            (d.into.obj _).map (discIntoIso d (u := b) rfl R.disc y R.into R.intoIso m).hom =
        (splitIntoIso d hc R.disc z β R.into R.intoIso m).hom

/-- The slit at zero carried once round. -/
def slitTurn : Path (slitHom.{w + 1} 0) (slitHom 0) :=
  (slitPath 0 (0 + 2 * π)).cast rfl (slitHom_add_two_pi 0).symm

variable {R} in
/-- The turn of discs in the slit at zero is the turn of their union there. -/
theorem move_turn_disc
    (τ : ∀ x : F.obj planeDisks, R.disc.obj x ⟶ R.disc.obj x)
    (hout : ∀ (x : F.obj planeDisks) (P : E),
      ((R.out.action.move planeDisks slitTurn).app x).app P ≫ ((R.outIso.app x).app P).hom =
        ((R.outIso.app x).app P).hom ≫ (d.loopOut P (R.disc.obj x)).hom ≫
          (d.out.map (τ x)).app P)
    (u : U.1 ⟶ Surface.plane false) (y : F.obj U) (P : E) :
    ((R.out.action.move U (pathPrecomp (Surface.continuous_comp false) u slitTurn rfl rfl)).app
        y).app P ≫ (discOutIso d (u := u) rfl R.disc y R.out R.outIso P).hom =
      (discOutIso d (u := u) rfl R.disc y R.out R.outIso P).hom ≫
        (d.loopOut P (R.disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y))).hom ≫
          (d.out.map (τ _)).app P := by
  rw [R.out.action.move_precomp (D := planeDisks) u slitTurn rfl rfl, SliceCocone.push_app]
  have h := hout (((F.map U planeDisks).obj ⟨u⟩).obj y) P
  simp only [NatTrans.comp_app, discOutIso, Iso.trans_hom, Iso.app_hom, Category.assoc,
    Functor.comp_obj] at h ⊢
  rw [← NatTrans.comp_app_assoc
      ((R.out.cocone.cell (D' := planeDisks) u (slitHom 0) _ rfl).inv.app y),
    Iso.inv_hom_id_app, NatTrans.id_app, Category.id_comp, h]

variable {R} in
/-- The turn of discs in the slit at zero is the turn of their union there. -/
theorem move_turn_disc_into
    (τ : ∀ x : F.obj planeDisks, R.disc.obj x ⟶ R.disc.obj x)
    (hinto : ∀ (x : F.obj planeDisks) (m : M),
      ((R.into.action.move planeDisks slitTurn).app x).app m ≫ ((R.intoIso.app x).app m).hom =
        ((R.intoIso.app x).app m).hom ≫ (d.loopIn m (R.disc.obj x)).hom ≫
          (d.into.map (τ x)).app m)
    (u : U.1 ⟶ Surface.plane false) (y : F.obj U) (m : M) :
    ((R.into.action.move U (pathPrecomp (Surface.continuous_comp false) u slitTurn rfl rfl)).app
        y).app m ≫ (discIntoIso d (u := u) rfl R.disc y R.into R.intoIso m).hom =
      (discIntoIso d (u := u) rfl R.disc y R.into R.intoIso m).hom ≫
        (d.loopIn m (R.disc.obj (((F.map U planeDisks).obj ⟨u⟩).obj y))).hom ≫
          (d.into.map (τ _)).app m := by
  rw [R.into.action.move_precomp (D := planeDisks) u slitTurn rfl rfl, SliceCocone.push_app]
  have h := hinto (((F.map U planeDisks).obj ⟨u⟩).obj y) m
  simp only [NatTrans.comp_app, discIntoIso, Iso.trans_hom, Iso.app_hom, Category.assoc,
    Functor.comp_obj] at h ⊢
  rw [← NatTrans.comp_app_assoc
      ((R.into.cocone.cell (D' := planeDisks) u (slitHom 0) _ rfl).inv.app y),
    Iso.inv_hom_id_app, NatTrans.id_app, Category.id_comp, h]

variable {R} in
/-- The turn of a disc, as the loop and the endomorphism of the disc, is natural. -/
theorem turnOut_natural
    (τ : ∀ x : F.obj planeDisks, R.disc.obj x ⟶ R.disc.obj x)
    (hout : ∀ (x : F.obj planeDisks) (P : E),
      ((R.out.action.move planeDisks slitTurn).app x).app P ≫ ((R.outIso.app x).app P).hom =
        ((R.outIso.app x).app P).hom ≫ (d.loopOut P (R.disc.obj x)).hom ≫
          (d.out.map (τ x)).app P)
    (x : F.obj planeDisks) {P P' : E} (g : P ⟶ P') :
    (d.loopOut P (R.disc.obj x)).hom ≫ (d.out.map (τ x)).app P ≫
        (d.out.obj (R.disc.obj x)).map g =
      (d.out.obj (R.disc.obj x)).map g ≫ (d.loopOut P' (R.disc.obj x)).hom ≫
        (d.out.map (τ x)).app P' := by
  have h := hout x
  simp only [Iso.app_hom] at h
  rw [← cancel_epi ((R.outIso.hom.app x).app P), ← reassoc_of% h P]
  change _ = (R.outIso.hom.app x).app P ≫ ((R.disc ⋙ d.out).obj x).map g ≫ _
  rw [← NatTrans.naturality_assoc, ← h P', NatTrans.naturality_assoc]
  exact congrArg (_ ≫ ·) ((R.outIso.hom.app x).naturality g).symm

variable {R} in
/-- If two nested discs are two layers, they turn as the inner one, as soon as one disc in the
slit at zero turns by its loop and an endomorphism, the same on both sides. -/
theorem RoundAttachments.hasTurns_of_layerSplit {inner outer : IncreasingMap}
    (hab : ∀ x y, inner x ≠ outer y) {pairs : Set (F.obj twoDisks)}
    (hsplit : ∀ y ∈ pairs, ∃ (x₁ x₂ : F.obj planeDisks) (S : LayerSplit R x₁ x₂ y),
      ∀ u v, S.glue u v = nestedHom hab v u)
    (τ : ∀ x : F.obj planeDisks, R.disc.obj x ⟶ R.disc.obj x)
    (hout : ∀ (x : F.obj planeDisks) (P : E),
      ((R.out.action.move planeDisks slitTurn).app x).app P ≫ ((R.outIso.app x).app P).hom =
        ((R.outIso.app x).app P).hom ≫ (d.loopOut P (R.disc.obj x)).hom ≫
          (d.out.map (τ x)).app P)
    (hinto : ∀ (x : F.obj planeDisks) (m : M),
      ((R.into.action.move planeDisks slitTurn).app x).app m ≫ ((R.intoIso.app x).app m).hom =
        ((R.intoIso.app x).app m).hom ≫ (d.loopIn m (R.disc.obj x)).hom ≫
          (d.into.map (τ x)).app m) :
    R.HasTurns hab pairs := by
  intro c hc y hy
  obtain ⟨x₁, x₂, S, hS⟩ := hsplit y hy
  let δ := (Path.refl (𝟙 (Surface.plane.{w + 1} false) ≫ slitHom 0)).prod
    (pathPrecomp (Surface.continuous_comp false) (𝟙 (Surface.plane.{w + 1} false)) slitTurn rfl rfl)
  suffices key : ∀ (h : twoDisks.{w}.1 ⟶ puncturedPlane.{w + 1})
      (_ : h = S.glue (𝟙 (Surface.plane false) ≫ slitHom 0)
        (𝟙 (Surface.plane false) ≫ slitHom 0))
      (γ : Path h h) (_ : ∀ t, γ t = δ.map S.continuous_glue t)
      (c : twoDisks.{w}.1 ⟶ Surface.plane false) (hc : c ≫ slitHom 0 = h),
      ∃ (a b : A) (τ : b ⟶ b)
        (α : R.disc.obj (((F.map twoDisks planeDisks).obj ⟨c⟩).obj y) ≅ (d.mul.obj a).obj b),
        (∀ P, ((R.out.action.move twoDisks γ).app y).app P ≫
            (splitOutIso d hc R.disc y α R.out R.outIso P).hom =
          (splitOutIso d hc R.disc y α R.out R.outIso P).hom ≫
            (d.loopOut ((d.out.obj a).obj P) b).hom ≫
              (d.out.map τ).app ((d.out.obj a).obj P)) ∧
        ∀ m, ((R.into.action.move twoDisks γ).app y).app m ≫
            (splitIntoIso d hc R.disc y α R.into R.intoIso m).hom =
          (splitIntoIso d hc R.disc y α R.into R.intoIso m).hom ≫
            (d.into.obj a).map ((d.loopIn m b).hom ≫ (d.into.map τ).app m) by
    refine key _ ?_ (nestedTurn hab) (fun t => ?_) c hc
    · rw [hS, Category.id_comp]
    · change nestedHom hab (slitHom (Path.segment (0 : ℝ) (0 + 2 * π) t)) (slitHom 0) =
        S.glue (𝟙 _ ≫ slitHom 0) (𝟙 _ ≫ slitHom (Path.segment (0 : ℝ) (0 + 2 * π) t))
      rw [hS, Category.id_comp, Category.id_comp]
  rintro _ rfl γ hγ c hc
  obtain rfl : γ = δ.map S.continuous_glue := Path.ext (funext hγ)
  obtain ⟨c', hc', β, ho, hi⟩ := S.exists_slit (𝟙 _) (𝟙 _)
  obtain rfl : c = c' := hom_eq_of_comp_eq _ (hc.trans hc'.symm)
  refine ⟨_, _, τ _, β, fun P => ?_, fun m => ?_⟩
  · rw [← ho P, ← Category.assoc, S.out_move]
    simp only [R.out.action.move_refl, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc]
    rw [reassoc_of% move_turn_disc τ hout (𝟙 _) x₂ _, turnOut_natural τ hout]
  · rw [← hi m, ← Category.assoc, S.into_move]
    simp only [R.into.action.move_refl, NatTrans.id_app, Category.comp_id, Category.assoc]
    rw [← Category.assoc (CategoryTheory.Functor.map _ _), discIntoIso_natural, Category.assoc,
      ← Functor.map_comp, move_turn_disc_into τ hinto (𝟙 _) x₂ m, Functor.map_comp]

namespace MarkedShift

variable {R} {k : Type w'} [CommRing k] [Preadditive E] [Linear k E] [Preadditive M] [Linear k M]
  {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T] {Q : MarkedShift d k T}
  {κ : Q.intoCocone R ≅ Q.outCocone R}

/-- The shift of discs in two layers is the shifts of the layers in turn. -/
theorem kappa_layers
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) = Q.slitShift R)
    {x : F.obj U} {y : F.obj V} {z : F.obj K} (S : LayerSplit R x y z) (P : E) (m : M)
    (u : U.1 ⟶ puncturedPlane) (v : V.1 ⟶ puncturedPlane) :
    kappaHom κ (S.glue u v) z P m ≫ (Q.functor.map (S.outSplit u v P).hom).app m =
      (Q.functor.obj P).map (S.intoSplit u v m).hom ≫
        kappaHom κ u x P (((R.into.cocone.leg V v).obj y).obj m) ≫
        kappaHom κ v y (((R.out.cocone.leg U u).obj x).obj P) m := by
  obtain ⟨a, ⟨γ⟩⟩ := exists_path_to_slit U.2 u
  obtain ⟨b, ⟨δ⟩⟩ := exists_path_to_slit V.2 v
  -- the layers in the slit
  have base : kappaHom κ (S.glue (a ≫ slitHom 0) (b ≫ slitHom 0)) z P m ≫
        (Q.functor.map (S.outSplit (a ≫ slitHom 0) (b ≫ slitHom 0) P).hom).app m =
      (Q.functor.obj P).map (S.intoSplit (a ≫ slitHom 0) (b ≫ slitHom 0) m).hom ≫
        kappaHom κ (a ≫ slitHom 0) x P (((R.into.cocone.leg V (b ≫ slitHom 0)).obj y).obj m) ≫
        kappaHom κ (b ≫ slitHom 0) y
          (((R.out.cocone.leg U (a ≫ slitHom 0)).obj x).obj P) m := by
    obtain ⟨c, hc, β, ho, hi⟩ := S.exists_slit a b
    rw [kappaHom_slit κ hκ hc, kappaHom_slit κ hκ rfl x, kappaHom_slit κ hκ rfl y,
      shift_eq_of_iso Q P m β]
    set eI := discIntoIso d (u := b) rfl R.disc y R.into R.intoIso
    set eO := discOutIso d (u := a) rfl R.disc x R.out R.outIso
    have hi' : (discIntoIso d hc R.disc z R.into R.intoIso m).hom ≫
        (d.into.map (β ≪≫ d.braid _ _).hom).app m ≫ (d.assocIn m _ _).inv =
          (S.intoSplit _ _ m).hom ≫ (discIntoIso d (u := a) rfl R.disc x R.into R.intoIso _).hom ≫
            (d.into.obj _).map (eI m).hom :=
      (hi m).symm
    have ho' : ((d.assocOut P _ _).hom ≫ (d.out.map β.inv).app P) ≫
        (discOutIso d hc R.disc z R.out R.outIso P).inv ≫ (S.outSplit _ _ P).hom =
        (d.out.obj _).map (eO P).inv ≫
          (discOutIso d (u := b) rfl R.disc y R.out R.outIso _).inv := by
      refine (Category.assoc _ _ _).trans ?_
      have : (splitOutIso d hc R.disc z β R.out R.outIso P).inv ≫ (S.outSplit _ _ P).hom =
          (d.out.obj _).map (eO P).inv ≫
            (discOutIso d (u := b) rfl R.disc y R.out R.outIso _).inv := by
        rw [Iso.inv_comp_eq, ← ho P]
        simp [eO, ← Functor.map_comp_assoc]
      simpa [splitOutIso] using this
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hi']
    simp only [← NatTrans.comp_app, ← Functor.map_comp, ho']
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [shift_natural_right_assoc]
    conv_rhs => rw [← NatTrans.naturality_assoc, shift_natural_left_assoc]
  -- the isotopy of the layers
  have ho := congrArg (fun t => (Q.functor.map t).app m) (S.out_move γ δ P)
  have hi := congrArg (Q.functor.obj P).map (S.into_move γ δ m)
  simp only [Functor.map_comp, NatTrans.comp_app] at ho hi
  let G := Q.functor.mapIso (((R.out.moveIso V δ).app y).app
    (((R.out.cocone.leg U (a ≫ slitHom 0)).obj x).obj P))
  let H := Q.functor.mapIso (((R.out.cocone.leg V v).obj y).mapIso
    (((R.out.moveIso U γ).app x).app P))
  refine (cancel_mono ((H.app m).hom ≫ (G.app m).hom)).1 ?_
  change (_ ≫ _) ≫ (Q.functor.map (((R.out.cocone.leg V v).obj y).map
      (((R.out.action.move U γ).app x).app P))).app m ≫
    (Q.functor.map (((R.out.action.move V δ).app y).app _)).app m = (_ ≫ _ ≫ _) ≫
    (Q.functor.map (((R.out.cocone.leg V v).obj y).map
      (((R.out.action.move U γ).app x).app P))).app m ≫
    (Q.functor.map (((R.out.action.move V δ).app y).app _)).app m
  simp only [Category.assoc]
  rw [← ho, ← kappaHom_move_assoc, base, reassoc_of% hi, kappaHom_move_assoc,
    kappaHom_natural_right_assoc, NatTrans.naturality_assoc, kappaHom_move,
    kappaHom_natural_left_assoc]

end MarkedShift

end FactorizationHomology.Bridge

end

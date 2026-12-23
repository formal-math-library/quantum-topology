/-
The class conjugated by agreements at an element with given picks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.LayerExtension
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingOverlap

/-!
# An identification on an overlap as a comparison of pairs

A functor out of the target agrees at one gluing of pairs with a bifunctor.  Conjugated by the
agreement, a path between the two gluings of the overlap is then the identification of a shift at an
element exactly where the comparison of the two glued pairs along the path is that shift.

* `DiskFunctor.pairAgreement`: the agreement at a pair.
* `DiskFunctor.throughHom_eq_pathCompare`: the conjugated class as a comparison.
* `DiskFunctor.RingOverlap.theta_eq_throughHom_iff`: the criterion.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE w vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {E : Type uE} [Category.{vE} E]

section Through

variable {M Z T : {X : C // P X}} {Φ : F.obj Z ⥤ E} {Ψ : F.obj M ⥤ E} {μ : Z.1 ⟶ M.1}

/-- Two morphisms carried in turn. -/
def carryTwice (a : T.1 ⟶ Z.1) (μ : Z.1 ⟶ M.1) (o : F.obj T) :
    (⟨T, o⟩ : F.Elements) ⟶ ⟨M, (F.app μ).obj ((F.app a).obj o)⟩ :=
  carry a o ≫ carry μ ((F.app a).obj o)

instance isIso_carryTwice (a : T.1 ⟶ Z.1) (μ : Z.1 ⟶ M.1) (o : F.obj T) :
    @IsIso (no_index (F.obj M)) _
      (no_index ((F.app (Hom.base (carryTwice a μ o))).obj o))
      (no_index ((F.app μ).obj ((F.app a).obj o)))
      (Hom.fibre (carryTwice a μ o)) :=
  isIso_fibre_comp' _ _

/-- The conjugated class is the comparison of the two composites. -/
theorem throughHom_eq_pathCompare (ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅ Φ) {a b : T.1 ⟶ Z.1}
    (ρ : Path (a ≫ μ) (b ≫ μ)) (o : F.obj T) :
    throughHom ξ ξ (Path.Homotopic.Quotient.mk ρ) o = ξ.inv.app _ ≫
      Ψ.map (pathCompare (carryTwice a μ o) (carryTwice b μ o) ρ).hom ≫ ξ.hom.app _ := by
  have hfib : ∀ (c : T.1 ⟶ Z.1),
      Hom.fibre (carryTwice c μ o) = (F.mapComp c μ _ rfl).hom.app o := fun c => by
    refine (comp_fibre _ _).trans ?_
    change (F.mapComp c μ _ rfl).hom.app o ≫ (F.app μ).map (𝟙 _) ≫ 𝟙 _ = _
    simp
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg Ψ.map ?_))
  simp only [pathCompare, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Iso.app_hom,
    Functor.mapIso_hom]
  refine congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·) (hfib b).symm)
  exact inv_eq_inv (e := (F.mapComp a μ _ rfl).app o) (hfib a)
where
  /-- The inverse of an equal map. -/
  inv_eq_inv {D : Type (w + 1)} [Category.{w} D] {x y : D} {f : x ⟶ y} {hf : IsIso f} {e : x ≅ y}
      (h : f = e.hom) : e.inv = @inv _ _ _ _ f hf := by
    subst h
    exact (IsIso.Iso.inv_hom e).symm

end Through

variable {X Y Z M : {X : C // P X}} {fst : Z.1 ⟶ X.1} {snd : Z.1 ⟶ Y.1}
  (π : F.Pairing X Y Z) (hfst : π.fst = fst) (hsnd : π.snd = snd) {μ : Z.1 ⟶ M.1}
  {B : F.obj X ⥤ F.obj Y ⥤ E} {Ψ : F.obj M ⥤ E}
  (ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅
    (F.app fst).prod' (F.app snd) ⋙ Functor.uncurry.obj B)

/-- The picks of a pair. -/
def pairPicks (x : F.obj X) (y : F.obj Y) :
    ((F.app fst).prod' (F.app snd)).obj (π.value.obj (x, y)) ≅ (x, y) :=
  Iso.prod (baseCompare (carry fst _) (π.proj₁ x y) hfst)
    (baseCompare (carry snd _) (π.proj₂ x y) hsnd)

/-- **The agreement at a pair.** -/
def pairAgreement (x : F.obj X) (y : F.obj Y) :
    Ψ.obj (((π.along μ).obj x).obj y) ≅ (B.obj x).obj y :=
  ξ.app (π.value.obj (x, y)) ≪≫ (Functor.uncurry.obj B).mapIso (pairPicks π hfst hsnd x y)

/-- The agreement is natural. -/
theorem pairAgreement_natural {x x' : F.obj X} {y y' : F.obj Y} (f : x ⟶ x') (g : y ⟶ y') :
    Ψ.map (((π.along μ).map f).app y ≫ ((π.along μ).obj x').map g) ≫
        (pairAgreement π hfst hsnd ξ x' y').hom =
      (pairAgreement π hfst hsnd ξ x y).hom ≫ (B.map f).app y ≫ (B.obj x').map g := by
  rw [← π.map_value_eq]
  have e : ((F.app fst).prod' (F.app snd)).map
        (π.value.map (show (x, y) ⟶ (x', y') from (f, g))) ≫
      (pairPicks π hfst hsnd x' y').hom = (pairPicks π hfst hsnd x y).hom ≫ (f, g) :=
    Prod.ext (baseCompare_natural (π.liftMap f g) _ _ (carry_natural _ _)
        (π.liftMap_proj₁ f g).symm)
      (baseCompare_natural (π.liftMap f g) _ _ (carry_natural _ _) (π.liftMap_proj₂ f g).symm)
  exact (reassoc_of% (ξ.hom.naturality (π.value.map (show (x, y) ⟶ (x', y') from (f, g))))) _
    |>.trans ((congrArg (_ ≫ ·) (((Functor.uncurry.obj B).map_comp _ _).symm.trans
      ((congrArg (Functor.uncurry.obj B).map e).trans ((Functor.uncurry.obj B).map_comp _ _)))).trans
        (Category.assoc _ _ _).symm)

namespace RingOverlap

variable {G : RingOverlap F} (π : F.Pairing G.left₀ G.right₀ G.both) (hfst : π.fst = G.fst)
  (hsnd : π.snd = G.snd) {μ : G.both.1 ⟶ M.1} {B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ E}
  (Θ : G.intoRing B ≅ G.outRing B) (ξ : (F.map G.both M).obj ⟨μ⟩ ⋙ Ψ ≅ G.bothValue B)
  (ρ : Path (G.left ≫ μ) (G.right ≫ μ))

/-- **The criterion**: at an element whose picks are those of two glued pairs, the identification
of a shift is the conjugated class exactly where the comparison of the pairs is the shift. -/
theorem theta_eq_throughHom_iff {o : F.obj G.three} {P₀ : F.obj G.left₀} {z : F.obj G.ring}
    {m : F.obj G.right₀} {n₀ : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.left₀, P₀⟩}
    {nR : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.ring, z⟩}
    {nM : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.right₀, m⟩} [IsIso (Hom.fibre n₀)]
    [IsIso (Hom.fibre nR)] [IsIso (Hom.fibre nM)] (h₀ : Hom.base n₀ = G.pickLeft)
    (hR : Hom.base nR = G.pickRing) (hM : Hom.base nM = G.pickRight)
    {W : F.Elements} (l : W ⟶ ⟨G.three, o⟩) [IsIso (Hom.fibre l)]
    (nI : W ⟶ π.pt P₀ ((G.actIn.obj m).obj z)) [IsIso (Hom.fibre nI)]
    (nO : W ⟶ π.pt ((G.actOut.obj P₀).obj z) m) [IsIso (Hom.fibre nO)]
    (bI : Hom.base nI = Hom.base l ≫ G.left) (bO : Hom.base nO = Hom.base l ≫ G.right)
    (eI₁ : nI ≫ π.proj₁ _ _ = l ≫ n₀)
    (eI₂ : nI ≫ π.proj₂ _ _ = l ≫ G.gluedIn o nR nM hR hM)
    (eO₁ : nO ≫ π.proj₁ _ _ = l ≫ G.gluedOut o n₀ nR h₀ hR) (eO₂ : nO ≫ π.proj₂ _ _ = l ≫ nM)
    (γ : Path (Hom.base nI ≫ μ) (Hom.base nO ≫ μ))
    (ht : ∀ t, γ t = Hom.base l ≫ ρ t) :
    (G.theta B Θ).hom.app o = throughHom ξ ξ (Path.Homotopic.Quotient.mk ρ) o ↔
      Ψ.map (pathCompare (nI ≫ π.toAlong P₀ ((G.actIn.obj m).obj z) μ)
          (nO ≫ π.toAlong ((G.actOut.obj P₀).obj z) m μ) γ).hom ≫
        (pairAgreement π hfst hsnd ξ ((G.actOut.obj P₀).obj z) m).hom =
      (pairAgreement π hfst hsnd ξ P₀ ((G.actIn.obj m).obj z)).hom ≫
        (Θ.app (P₀, m)).hom.app z := by
  let f := baseCompare nI (l ≫ carry G.left o) bI.symm
  let g := baseCompare nO (l ≫ carry G.right o) bO.symm
  have hf : nI ≫ lift f.hom = l ≫ carry G.left o := lift_baseCompare _ _ _
  have hg : nO ≫ lift g.hom = l ≫ carry G.right o := lift_baseCompare _ _ _
  have key := pathCompare_natural (n := nI ≫ π.toAlong P₀ ((G.actIn.obj m).obj z) μ)
    (n' := nO ≫ π.toAlong ((G.actOut.obj P₀).obj z) m μ)
    (m := carryTwice G.left μ o)
    (m' := carryTwice G.right μ o) l γ ρ
    (f := (F.app μ).map f.hom) (g := (F.app μ).map g.hom)
    ((Category.assoc _ _ _).trans ((congrArg (nI ≫ ·) (carry_natural μ f.hom)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ carry μ _) hf).trans (Category.assoc _ _ _)))))
    ((Category.assoc _ _ _).trans ((congrArg (nO ≫ ·) (carry_natural μ g.hom)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ carry μ _) hg).trans (Category.assoc _ _ _))))) ht
  have hl : ((F.app G.fst).prod' (F.app G.snd)).map f.hom ≫
      (G.leftPicks o n₀ nR nM h₀ hR hM).hom = (pairPicks π hfst hsnd P₀ _).hom :=
    Prod.ext (map_compare l nI hf eI₁ _ hfst) (map_compare l nI hf eI₂ _ hsnd)
  have hr : ((F.app G.fst).prod' (F.app G.snd)).map g.hom ≫
      (G.rightPicks o n₀ nR nM h₀ hR hM).hom = (pairPicks π hfst hsnd _ m).hom :=
    Prod.ext (map_compare l nO hg eO₁ _ hfst) (map_compare l nO hg eO₂ _ hsnd)
  rw [throughHom_eq_pathCompare, G.theta_hom_app B Θ h₀ hR hM]
  exact chain Ψ (Functor.uncurry.obj B) ((F.app G.fst).prod' (F.app G.snd)) ξ f g
    (G.leftPicks o n₀ nR nM h₀ hR hM) (G.rightPicks o n₀ nR nM h₀ hR hM)
    (pairPicks π hfst hsnd P₀ _) (pairPicks π hfst hsnd _ m) key hl hr
    ((Θ.app (P₀, m)).app z)
where
  /-- The comparison of morphisms is the only map between them. -/
  lift_baseCompare {W : F.Elements} {V : {X : C // P X}} {a b : F.obj V} (n : W ⟶ ⟨V, a⟩)
      (n' : W ⟶ ⟨V, b⟩) [IsIso (Hom.fibre (Y := ⟨V, a⟩) n)] [IsIso (Hom.fibre (Y := ⟨V, b⟩) n')]
      (h : Hom.base (Y := ⟨V, b⟩) n' = Hom.base (Y := ⟨V, a⟩) n) :
      n ≫ lift (baseCompare n n' h).hom = n' := by
    have e := move_comp_lift_pathCompare (n := n) (n' := n')
      ((Path.refl (Hom.base (Y := ⟨V, a⟩) n)).cast rfl h)
    rwa [move_eq_self n _ fun _ => rfl] at e
  /-- A comparison seen through a map. -/
  map_compare {W : F.Elements} {U U' V : {X : C // P X}} {a : F.obj U} {o : F.obj U'} {x : F.obj V}
      {c : U'.1 ⟶ U.1} (l : W ⟶ ⟨U', o⟩) [IsIso (Hom.fibre (Y := ⟨U', o⟩) l)]
      (n : W ⟶ ⟨U, a⟩) {φ : a ⟶ (F.app c).obj o} {p : U.1 ⟶ V.1}
      {q : (⟨U, a⟩ : F.Elements) ⟶ ⟨V, x⟩} [IsIso (Hom.fibre q)]
      {k : (⟨U', o⟩ : F.Elements) ⟶ ⟨V, x⟩} [IsIso (Hom.fibre k)]
      (hφ : n ≫ lift φ = l ≫ carry c o) (e : n ≫ q = l ≫ k)
      (hk : Hom.base k = Hom.base (carry c o ≫ carry p ((F.app c).obj o))) (hq : Hom.base q = p)
      [IsIso (Hom.fibre (Y := ⟨U, a⟩) n)] :
      (F.app p).map φ ≫ (baseCompare (carry c o ≫ carry p _) k hk).hom =
        (baseCompare (carry p a) q hq).hom := by
    refine lift_injective_comp (n ≫ carry p a) ?_
    rw [← lift_comp_lift, Category.assoc, Category.assoc, ← Category.assoc (carry p a),
      carry_natural, Category.assoc, ← Category.assoc n, hφ, Category.assoc,
      ← Category.assoc (carry c o), lift_baseCompare, lift_baseCompare]
    exact e.symm
  /-- The criterion, abstractly. -/
  chain {U V D : Type (w + 1)} [Category.{w} U] [Category.{w} V] [Category.{w} D] (Ψ : V ⥤ E)
      (L : D ⥤ E) (K : U ⥤ D) {I : U ⥤ V} (ξ : I ⋙ Ψ ≅ K ⋙ L) {a b a' b' : U} {p q : D}
      (f : a ≅ a') (g : b ≅ b') (lp : K.obj a' ≅ p) (rp : K.obj b' ≅ q)
      (pa : K.obj a ≅ p) (pb : K.obj b ≅ q) {γ : I.obj a ⟶ I.obj b} {ρ : I.obj a' ⟶ I.obj b'}
      (key : γ ≫ I.map g.hom = I.map f.hom ≫ ρ) (hl : K.map f.hom ≫ lp.hom = pa.hom)
      (hr : K.map g.hom ≫ rp.hom = pb.hom) (θ : L.obj p ≅ L.obj q) :
      (L.mapIso lp ≪≫ θ ≪≫ (L.mapIso rp).symm).hom =
          ξ.inv.app a' ≫ Ψ.map ρ ≫ ξ.hom.app b' ↔
        Ψ.map γ ≫ (ξ.app b ≪≫ L.mapIso pb).hom = (ξ.app a ≪≫ L.mapIso pa).hom ≫ θ.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom,
      ← hl, ← hr, Functor.map_comp, Category.assoc]
    have n₁ := ξ.hom.naturality f.hom
    have n₂ := ξ.hom.naturality g.hom
    simp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
    rw [← reassoc_of% n₁, ← reassoc_of% n₂, ← Functor.map_comp_assoc, key,
      Functor.map_comp_assoc, cancel_epi (Ψ.map (I.map f.hom)), ← cancel_epi (ξ.hom.app a'),
      ← cancel_mono (L.map rp.hom)]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.map_inv_hom_id, Category.comp_id,
      Functor.comp_obj]
    exact eq_comm

end RingOverlap

end FactorizationHomology.Bridge.DiskFunctor

end

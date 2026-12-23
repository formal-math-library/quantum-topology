import Canon.HigherFusion.FusionTwo.GradedTwoVect
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory

/-!
# Twisted graded 2-vector spaces as a monoidal 2-category

For a group `G` and a normalised 4-cocycle `ω` on `G` with values in the units of a field `k`, the
2-category of `G`-graded 2-vector spaces has a monoidal structure whose tensor product is graded
convolution and whose pentagonator is multiplication by `ω` of the four degrees.

## Main definitions

* `HigherFusion.GradedTwoVect.monoidal`: the monoidal 2-category `2Vect_G^ω`.
-/

universe w₁ v₁ u₁ u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

namespace HigherFusion

namespace GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

/-- The identity functor. -/
noncomputable abbrev idHom (X : GradedTwoVect k G) : X ⟶ X := 𝟙 X

/-- A monomial matrix into a functor with one basis vector at each summand is determined by its
coefficients. -/
theorem monoHom_congr_of_injective {X Y : GradedTwoVect k G} {f g : X ⟶ Y}
    {e e' : f.basis ≃ g.basis} {c c' : f.basis → k} {hs ht hs' ht'}
    (hg : Function.Injective g.src) (hc : ∀ b, c b = c' b) :
    monoHom e c hs ht = monoHom e' c' hs' ht' :=
  monoHom_congr (fun b => hg ((hs b).trans (hs' b).symm)) hc

omit [Field k] in
theorem injective_src_comp {X Y Z : GradedTwoVect k G} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Function.Injective f.src) (hg : Function.Injective g.src) :
    Function.Injective (f ≫ g).src := by
  intro p q h
  have h₁ : p.fst = q.fst := hf h
  exact Meet.ext h₁ (hg (p.meet.symm.trans ((congrArg f.tgt h₁).trans q.meet)))

/-- Two monomial matrices agree at a pair of entries. -/
theorem monoHom_mat_congr {X Y X' Y' : GradedTwoVect k G} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    {e : f.basis ≃ g.basis} {c : f.basis → k} {hs ht} {e' : f'.basis ≃ g'.basis}
    {c' : f'.basis → k} {hs' ht'} {b : f.basis} {d : g.basis} {b' : f'.basis} {d' : g'.basis}
    (h : e b = d ↔ e' b' = d') (hc : c b = c' b') :
    (monoHom e c hs ht).mat b d = (monoHom e' c' hs' ht').mat b' d' := by
  change ite _ _ _ = ite _ _ _
  by_cases hd : e b = d
  · rw [if_pos hd, if_pos (h.1 hd), hc]
  · rw [if_neg hd, if_neg (fun h' => hd (h.2 h'))]

/-! ### Transformations by relabelling -/

section Reindex

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- A bijection of summands at each object. -/
abbrev SummandEquivs (F H : C ⥤ᵖ GradedTwoVect k G) := ∀ a : C, (F.obj a).ι ≃ (H.obj a).ι

/-- A bijection of bases at each 1-morphism. -/
abbrev BasisEquivs (F H : C ⥤ᵖ GradedTwoVect k G) :=
  ∀ {a b : C} (f : a ⟶ b), (F.map f).basis ≃ (H.map f).basis

/-- The bijections `e` of summands and `φ` of bases carry the pseudofunctor `F` to `H`: they keep
degrees and ends, and the two pseudofunctors have the same matrices in the corresponding bases. -/
def IsReindexing (F H : C ⥤ᵖ GradedTwoVect k G) (e : SummandEquivs F H)
    (φ : BasisEquivs F H) : Prop :=
  (∀ a x, (H.obj a).deg (e a x) = (F.obj a).deg x) ∧
    (∀ {a b : C} (f : a ⟶ b) p, (H.map f).src (φ f p) = e a ((F.map f).src p)) ∧
    (∀ {a b : C} (f : a ⟶ b) p, (H.map f).tgt (φ f p) = e b ((F.map f).tgt p)) ∧
    (∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g) p q,
      (H.map₂ η).mat (φ f p) (φ g q) = (F.map₂ η).mat p q) ∧
    (∀ (a : C) (p : (F.map (𝟙 a)).basis) (x : (F.obj a).ι),
      (H.mapId a).hom.mat (φ (𝟙 a) p) (e a x) = (F.mapId a).hom.mat p x) ∧
    ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (p : (F.map (f ≫ g)).basis)
      (q : (F.map f ≫ F.map g).basis)
      (h : (H.map f).tgt (φ f q.fst) = (H.map g).src (φ g q.snd)),
      (H.mapComp f g).hom.mat (φ (f ≫ g) p) (Meet.mk (φ f q.fst) (φ g q.snd) h) =
        (F.mapComp f g).hom.mat p q

namespace IsReindexing

variable {F H : C ⥤ᵖ GradedTwoVect k G} {e : SummandEquivs F H} {φ : BasisEquivs F H}
  (R : IsReindexing F H e φ)

include R

theorem deg_e (a : C) (x : (F.obj a).ι) : (H.obj a).deg (e a x) = (F.obj a).deg x := R.1 a x

theorem src_φ {a b : C} (f : a ⟶ b) (p : (F.map f).basis) :
    (H.map f).src (φ f p) = e a ((F.map f).src p) :=
  R.2.1 f p

theorem tgt_φ {a b : C} (f : a ⟶ b) (p : (F.map f).basis) :
    (H.map f).tgt (φ f p) = e b ((F.map f).tgt p) :=
  R.2.2.1 f p

theorem map₂_φ {a b : C} {f g : a ⟶ b} (η : f ⟶ g) (p : (F.map f).basis)
    (q : (F.map g).basis) : (H.map₂ η).mat (φ f p) (φ g q) = (F.map₂ η).mat p q :=
  R.2.2.2.1 η p q

theorem mapId_φ (a : C) (p : (F.map (𝟙 a)).basis) (x : (F.obj a).ι) :
    (H.mapId a).hom.mat (φ (𝟙 a) p) (e a x) = (F.mapId a).hom.mat p x :=
  R.2.2.2.2.1 a p x

theorem mapComp_φ {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (p : (F.map (f ≫ g)).basis)
    (q : (F.map f ≫ F.map g).basis)
    (h : (H.map f).tgt (φ f q.fst) = (H.map g).src (φ g q.snd)) :
    (H.mapComp f g).hom.mat (φ (f ≫ g) p) (Meet.mk (φ f q.fst) (φ g q.snd) h) =
      (F.mapComp f g).hom.mat p q :=
  R.2.2.2.2.2 f g p q h

/-- The component at `a`. -/
@[implicit_reducible]
def app (a : C) : F.obj a ⟶ H.obj a := reindex (e a) (R.deg_e a)

/-- The bijection of bases of a naturality square. -/
def squareEquiv {a b : C} (f : a ⟶ b) :
    (F.map f ≫ R.app b).basis ≃ (R.app a ≫ H.map f).basis where
  toFun p := Meet.mk ((F.map f).src p.fst) (φ f p.fst) (R.src_φ f p.fst).symm
  invFun q := Meet.mk ((φ f).symm q.snd) ((F.map f).tgt ((φ f).symm q.snd)) rfl
  left_inv p := Meet.ext ((φ f).symm_apply_apply _)
    ((congrArg (F.map f).tgt ((φ f).symm_apply_apply _)).trans p.meet)
  right_inv q := Meet.ext ((e a).injective (by
    rw [← R.src_φ f ((φ f).symm q.snd), (φ f).apply_symm_apply]; exact q.meet.symm))
    ((φ f).apply_symm_apply _)

theorem squareEquiv_src {a b : C} (f : a ⟶ b) :
    ∀ p, (R.app a ≫ H.map f).src (R.squareEquiv f p) = (F.map f ≫ R.app b).src p :=
  fun _ => rfl

theorem squareEquiv_tgt {a b : C} (f : a ⟶ b) :
    ∀ p, (R.app a ≫ H.map f).tgt (R.squareEquiv f p) = (F.map f ≫ R.app b).tgt p :=
  fun p => (R.tgt_φ f p.fst).trans (congrArg (e b) p.meet)

/-- The strong transformation of a reindexing. -/
noncomputable def toStrongTrans : F ⟶ H where
  app a := R.app a
  naturality f := relabel (R.squareEquiv f) (R.squareEquiv_src f) (R.squareEquiv_tgt f)
  naturality_naturality {a b f g} η := by
    ext p q
    rw [monoIso_hom, monoIso_hom, comp_monoHom_mat, monoHom_comp_mat, whiskerLeft_mat,
      whiskerRight_mat]
    simp only [Units.val_one, one_mul, mul_one]
    obtain ⟨q, rfl⟩ := (R.squareEquiv g).surjective q
    rw [Equiv.symm_apply_apply]
    change _ = if (F.map f).src p.fst = (F.map g).src q.fst then
      (H.map₂ η).mat (φ f p.fst) (φ g q.fst) else 0
    rw [R.map₂_φ]
    by_cases h : (F.map₂ η).mat p.fst q.fst = 0
    · simp [h]
    · obtain ⟨h₁, h₂⟩ := (F.map₂ η).ends h
      rw [if_pos (show p.snd = q.snd from p.meet.symm.trans (h₂.trans q.meet)), if_pos h₁]
  naturality_id a := by
    ext p q
    rw [monoIso_hom, monoHom_comp_mat, leftUnitor_eq, rightUnitor_eq, monoIso_hom, monoIso_inv,
      monoHom_comp, comp_monoHom_mat, whiskerLeft_mat, whiskerRight_mat]
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    obtain ⟨⟨x, y⟩, hxy⟩ := q
    change (e a) x = y at hxy
    subst hxy
    change (if (F.map (𝟙 a)).src p.fst = x then
      (H.mapId a).hom.mat (φ (𝟙 a) p.fst) (e a x) else 0) =
      if p.snd = x then (F.mapId a).hom.mat p.fst x else 0
    have hm := R.mapId_φ a p.fst x
    by_cases h : (F.mapId a).hom.mat p.fst x = 0
    · rw [hm, h]
      split_ifs <;> rfl
    · obtain ⟨h₁, h₂⟩ := (F.mapId a).hom.ends h
      rw [if_pos (show (F.map (𝟙 a)).src p.fst = x from h₁),
        if_pos (show p.snd = x from p.meet.symm.trans h₂), hm]
  naturality_comp {a b c} f g := by
    ext p q
    simp only [monoIso_hom, monoIso_inv, associator_eq, Units.val_one, inv_one,
      whiskerLeft_monoHom, monoHom_whiskerRight, monoHom_comp]
    rw [monoHom_comp_mat, comp_monoHom_mat, whiskerLeft_mat, whiskerRight_mat]
    simp only [one_mul, mul_one]
    obtain ⟨⟨x, ⟨⟨u, v⟩, huv⟩⟩, hx⟩ := q
    obtain ⟨u, rfl⟩ := (φ f).surjective u
    obtain ⟨v, rfl⟩ := (φ g).surjective v
    have hx' : (F.map f).src u = x := (e a).injective ((R.src_φ f u).symm.trans hx.symm)
    have h' : (F.map f).tgt u = (F.map g).src v :=
      (e b).injective ((R.tgt_φ f u).symm.trans (huv.trans (R.src_φ g v)))
    change (if (F.map (f ≫ g)).src p.fst = x then
      (H.mapComp f g).hom.mat (φ (f ≫ g) p.fst) (Meet.mk (φ f u) (φ g v) huv) else 0) = _
    rw [R.mapComp_φ f g p.fst (Meet.mk u v h') huv]
    simp only [Equiv.symm_trans_apply]
    have hv : (φ g).symm (φ g v) = v := (φ g).symm_apply_apply v
    have hq : ∀ h, (Meet.mk ((φ f).symm (φ f u)) ((φ g).symm (φ g v)) h :
        Meet (F.map f) (F.map g)) = (Meet.mk u v h') :=
      fun h => Meet.ext ((φ f).symm_apply_apply u) hv
    change _ = @ite k (p.snd = (F.map g).tgt ((φ g).symm (φ g v))) (Classical.propDecidable _)
      ((F.mapComp f g).hom.mat p.fst (Meet.mk ((φ f).symm (φ f u)) ((φ g).symm (φ g v)) _)) 0
    refine Eq.trans ?_ (congrArg₂ (fun z w => @ite k (p.snd = (F.map g).tgt z)
      (Classical.propDecidable _) ((F.mapComp f g).hom.mat p.fst w) 0) hv.symm (hq _).symm)
    by_cases h : (F.mapComp f g).hom.mat p.fst (Meet.mk u v h') = 0
    · simp [h]
    · obtain ⟨h₁, h₂⟩ := (F.mapComp f g).hom.ends h
      rw [if_pos (show (F.map (f ≫ g)).src p.fst = x from h₁.trans hx'),
        if_pos (show p.snd = (F.map g).tgt v from p.meet.symm.trans h₂)]

theorem symm : IsReindexing H F (fun a => (e a).symm) (fun f => (φ f).symm) := by
  refine ⟨fun a x => ?_, fun {a b} f p => ?_, fun {a b} f p => ?_, fun {a b f g} η p q => ?_,
    fun a p x => ?_, fun {a b c} f g p q h => ?_⟩
  · rw [← R.deg_e a ((e a).symm x), Equiv.apply_symm_apply]
  · exact (e a).eq_symm_apply.2 (by rw [← R.src_φ, Equiv.apply_symm_apply])
  · exact (e b).eq_symm_apply.2 (by rw [← R.tgt_φ, Equiv.apply_symm_apply])
  · rw [← R.map₂_φ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [← R.mapId_φ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [← R.mapComp_φ f g _ (Meet.mk ((φ f).symm q.fst) ((φ g).symm q.snd) h)
      (((congrArg (H.map f).tgt ((φ f).apply_symm_apply _)).trans q.meet).trans
        (congrArg (H.map g).src ((φ g).apply_symm_apply _).symm)),
      Equiv.apply_symm_apply]
    exact congrArg ((H.mapComp f g).hom.mat p)
      (Meet.ext ((φ f).apply_symm_apply _) ((φ g).apply_symm_apply _))

/-- The bijection of bases of `R ≫ R⁻¹` and the identity. -/
def unitEquiv (a : C) : Hom.basis (idHom (F.obj a)) ≃ (R.app a ≫ R.symm.app a).basis where
  toFun x := Meet.mk x (e a x) rfl
  invFun p := p.fst
  left_inv _ := rfl
  right_inv p := Meet.ext rfl p.meet

theorem unitEquiv_src (a : C) :
    ∀ x, (R.app a ≫ R.symm.app a).src (R.unitEquiv a x) = Hom.src (idHom (F.obj a)) x :=
  fun _ => rfl

theorem unitEquiv_tgt (a : C) :
    ∀ x, (R.app a ≫ R.symm.app a).tgt (R.unitEquiv a x) = Hom.tgt (idHom (F.obj a)) x :=
  fun x => (e a).symm_apply_apply x

/-- The unit `1 ≅ R ≫ R⁻¹` of the equivalence of a reindexing. -/
noncomputable def unitIso : 𝟙 F ≅ R.toStrongTrans ≫ R.symm.toStrongTrans :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => relabel (R.unitEquiv a) (R.unitEquiv_src a) (R.unitEquiv_tgt a))
    (fun {a b} f => by
      rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom]
      simp only [Pseudofunctor.StrongTrans.comp_app, toStrongTrans, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
        Units.val_one, inv_one, whiskerLeft_monoHom, monoHom_whiskerRight, monoHom_comp]
      erw [monoIso_hom, monoIso_hom]
      erw [whiskerLeft_monoHom, monoHom_whiskerRight]
      repeat erw [monoHom_comp]
      exact monoHom_congr (fun x => Meet.ext (Meet.ext rfl (R.src_φ f x.fst))
        ((φ f).symm_apply_apply x.fst))
        (fun _ => by simp))

/-- The adjoint equivalence of a reindexing. -/
noncomputable def toEquivalence : Bicategory.Equivalence F H :=
  Bicategory.Equivalence.mkOfAdjointifyCounit R.unitIso R.symm.unitIso.symm

end IsReindexing

end Reindex

/-! ### The tensor product -/

variable [Monoid G] {X Y Z W : GradedTwoVect k G}

/-- Graded convolution on objects: pairs of summands, degrees multiplied. -/
@[implicit_reducible]
def tensorObj (X Y : GradedTwoVect k G) : GradedTwoVect k G :=
  ⟨X.ι × Y.ι, fun p => X.deg p.1 * Y.deg p.2⟩

omit [Field k] in
theorem deg_tensorObj {X' Y' : GradedTwoVect k G} (f : X ⟶ X') (g : Y ⟶ Y')
    (b : f.basis × g.basis) :
    (tensorObj X' Y').deg (f.tgt b.1, g.tgt b.2) = (tensorObj X Y).deg (f.src b.1, g.src b.2) :=
  congrArg₂ (· * ·) (f.deg_tgt b.1) (g.deg_tgt b.2)

/-- Graded convolution on functors: pairs of basis vectors. -/
@[implicit_reducible]
def tensorMap {X' Y' : GradedTwoVect k G} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨f.basis × g.basis, fun b => (f.src b.1, g.src b.2), fun b => (f.tgt b.1, g.tgt b.2),
    deg_tensorObj f g⟩

section Tensor

variable {X' Y' X'' Y'' : GradedTwoVect k G}

/-- The Kronecker product of matrices. -/
noncomputable def tensorMap₂ {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorMap f g ⟶ tensorMap f' g' :=
  ⟨fun b c => η.mat b.1 c.1 * θ.mat b.2 c.2,
    fun b c h => by
      by_contra hne
      obtain ⟨h₁, h₁'⟩ := η.ends (left_ne_zero_of_mul hne)
      obtain ⟨h₂, h₂'⟩ := θ.ends (right_ne_zero_of_mul hne)
      exact h ⟨Prod.ext h₁ h₂, Prod.ext h₁' h₂'⟩⟩

omit [Field k] in
theorem prodCongr_src {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) (hs : ∀ b, f'.src (e b) = f.src b)
    (hs' : ∀ b, g'.src (e' b) = g.src b) :
    ∀ b, (tensorMap f' g').src (e.prodCongr e' b) = (tensorMap f g).src b :=
  fun b => Prod.ext (hs b.1) (hs' b.2)

omit [Field k] in
theorem prodCongr_tgt {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) (ht : ∀ b, f'.tgt (e b) = f.tgt b)
    (ht' : ∀ b, g'.tgt (e' b) = g.tgt b) :
    ∀ b, (tensorMap f' g').tgt (e.prodCongr e' b) = (tensorMap f g).tgt b :=
  fun b => Prod.ext (ht b.1) (ht' b.2)

@[simp]
theorem tensorMap₂_monoHom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) (c : f.basis → k) (c' : g.basis → k) (hs ht hs' ht') :
    tensorMap₂ (monoHom e c hs ht) (monoHom e' c' hs' ht') =
      monoHom (f := tensorMap f g) (g := tensorMap f' g') (e.prodCongr e')
        (fun b => c b.1 * c' b.2) (prodCongr_src e e' hs hs')
        (prodCongr_tgt e e' ht ht') := by
  ext b d
  change (if e b.1 = d.1 then c b.1 else 0) * (if e' b.2 = d.2 then c' b.2 else 0) =
    @ite k ((e b.1, e' b.2) = d) (Classical.propDecidable _) (c b.1 * c' b.2) 0
  by_cases h₁ : e b.1 = d.1 <;> by_cases h₂ : e' b.2 = d.2 <;> simp [h₁, h₂, Prod.ext_iff]

/-- Pairs of meeting vectors are meeting pairs of vectors. -/
def interchange (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (tensorMap (f ≫ f') (g ≫ g')).basis ≃ (tensorMap f g ≫ tensorMap f' g').basis where
  toFun p := Meet.mk (p.1.fst, p.2.fst) (p.1.snd, p.2.snd) (Prod.ext p.1.meet p.2.meet)
  invFun q := (Meet.mk q.fst.1 q.snd.1 (congrArg Prod.fst q.meet),
    Meet.mk q.fst.2 q.snd.2 (congrArg Prod.snd q.meet))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Field k] in
theorem interchange_src (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    ∀ p, (tensorMap f g ≫ tensorMap f' g').src (interchange f f' g g' p) =
      (tensorMap (f ≫ f') (g ≫ g')).src p :=
  fun _ => rfl

omit [Field k] in
theorem interchange_tgt (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    ∀ p, (tensorMap f g ≫ tensorMap f' g').tgt (interchange f f' g g' p) =
      (tensorMap (f ≫ f') (g ≫ g')).tgt p :=
  fun _ => rfl

end Tensor

omit [Field k] in
theorem tensorId_src (X Y : GradedTwoVect k G) :
    ∀ b, Hom.src (idHom (tensorObj X Y)) (Equiv.refl (tensorMap (𝟙 X) (𝟙 Y)).basis b) =
      (tensorMap (𝟙 X) (𝟙 Y)).src b :=
  fun _ => rfl

omit [Field k] in
theorem tensorId_tgt (X Y : GradedTwoVect k G) :
    ∀ b, Hom.tgt (idHom (tensorObj X Y)) (Equiv.refl (tensorMap (𝟙 X) (𝟙 Y)).basis b) =
      (tensorMap (𝟙 X) (𝟙 Y)).tgt b :=
  fun _ => rfl

variable (k G) in
/-- The convolution product of graded 2-vector spaces: the summands of `X ⊗ Y` are the pairs of a
summand of each, of the product of their degrees, and functors and natural transformations are
multiplied by the Kronecker product.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.41
Convention: defined for any monoid `G`; the compositors relabel pairs of basis vectors. -/
noncomputable def tensor : GradedTwoVect k G × GradedTwoVect k G ⥤ᵖ GradedTwoVect k G where
  obj P := tensorObj P.1 P.2
  map f := tensorMap f.1 f.2
  map₂ η := tensorMap₂ η.1 η.2
  map₂_id f := by
    change tensorMap₂ (𝟙 f.1) (𝟙 f.2) = _
    rw [id_eq_monoHom, id_eq_monoHom, id_eq_monoHom, tensorMap₂_monoHom]
    exact monoHom_congr (fun _ => rfl) (fun _ => mul_one 1)
  map₂_comp η θ := by
    ext b d
    change (η.1 ≫ θ.1).mat b.1 d.1 * (η.2 ≫ θ.2).mat b.2 d.2 =
      ∑ c : _ × _, (η.1.mat b.1 c.1 * η.2.mat b.2 c.2) * (θ.1.mat c.1 d.1 * θ.2.mat c.2 d.2)
    rw [comp_mat, comp_mat, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  mapId P := relabel (Equiv.refl _) (tensorId_src P.1 P.2) (tensorId_tgt P.1 P.2)
  mapComp f g := relabel (interchange f.1 g.1 f.2 g.2) (interchange_src f.1 g.1 f.2 g.2)
    (interchange_tgt f.1 g.1 f.2 g.2)
  map₂_whisker_left f g h η := by
    ext p q
    change (f.1 ◁ η.1).mat p.1 q.1 * (f.2 ◁ η.2).mat p.2 q.2 = _
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, whiskerLeft_mat]
    change _ = @ite k ((p.1.fst, p.2.fst) = (q.1.fst, q.2.fst)) (Classical.propDecidable _)
      (η.1.mat p.1.snd q.1.snd * η.2.mat p.2.snd q.2.snd) 0
    by_cases h₁ : p.1.fst = q.1.fst <;> by_cases h₂ : p.2.fst = q.2.fst <;>
      simp [h₁, h₂, Prod.ext_iff]
  map₂_whisker_right η h := by
    ext p q
    change (η.1 ▷ h.1).mat p.1 q.1 * (η.2 ▷ h.2).mat p.2 q.2 = _
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, whiskerRight_mat]
    change _ = @ite k ((p.1.snd, p.2.snd) = (q.1.snd, q.2.snd)) (Classical.propDecidable _)
      (η.1.mat p.1.fst q.1.fst * η.2.mat p.2.fst q.2.fst) 0
    by_cases h₁ : p.1.snd = q.1.snd <;> by_cases h₂ : p.2.snd = q.2.snd <;>
      simp [h₁, h₂, Prod.ext_iff]
  map₂_associator f g h := by
    change tensorMap₂ (α_ f.1 g.1 h.1).hom (α_ f.2 g.2 h.2).hom = _
    simp only [monoIso_hom, monoIso_inv, associator_eq, Units.val_one, inv_one,
      whiskerLeft_monoHom, monoHom_whiskerRight, monoHom_comp, tensorMap₂_monoHom]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  map₂_left_unitor f := by
    change tensorMap₂ (λ_ f.1).hom (λ_ f.2).hom = _
    simp only [monoIso_hom, leftUnitor_eq, Units.val_one,
      monoHom_whiskerRight, monoHom_comp, tensorMap₂_monoHom]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  map₂_right_unitor f := by
    change tensorMap₂ (ρ_ f.1).hom (ρ_ f.2).hom = _
    simp only [monoIso_hom, rightUnitor_eq, Units.val_one,
      whiskerLeft_monoHom, monoHom_comp, tensorMap₂_monoHom]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

variable (k G) in
/-- The reindexing `((x, y), z) ↦ (x, (y, z))` between the two triple convolutions. -/
theorem isReindexing_assoc :
    IsReindexing (tensorLeftAssoc (tensor k G)) (tensorRightAssoc (tensor k G))
      (fun P => Equiv.prodAssoc P.1.1.ι P.1.2.ι P.2.ι)
      (fun f => Equiv.prodAssoc f.1.1.basis f.1.2.basis f.2.basis) := by
  refine ⟨fun P x => (mul_assoc _ _ _).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact fun _ _ _ => (mul_assoc _ _ _).symm
  · intro P p x
    change (tensorMap₂ (𝟙 (𝟙 P.1.1)) (tensorMap₂ (𝟙 (𝟙 P.1.2)) (𝟙 (𝟙 P.2))) ≫
        tensorMap₂ (𝟙 (𝟙 P.1.1)) (relabel (Equiv.refl _) (tensorId_src P.1.2 P.2)
          (tensorId_tgt P.1.2 P.2)).hom ≫
        (relabel (Equiv.refl _) (tensorId_src P.1.1 (tensorObj P.1.2 P.2))
          (tensorId_tgt P.1.1 (tensorObj P.1.2 P.2))).hom).mat _ _ =
      (tensorMap₂ (relabel (Equiv.refl _) (tensorId_src P.1.1 P.1.2)
          (tensorId_tgt P.1.1 P.1.2)).hom (𝟙 (𝟙 P.2)) ≫
        (relabel (Equiv.refl _) (tensorId_src (tensorObj P.1.1 P.1.2) P.2)
          (tensorId_tgt (tensorObj P.1.1 P.1.2) P.2)).hom).mat _ _
    simp only [id_eq_monoHom, monoIso_hom, Units.val_one, tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr (Equiv.prodAssoc P.1.1.ι P.1.2.ι P.2.ι).injective.eq_iff
      (by simp only [mul_one])
  · intro _ _ _ f g p q h
    change (tensorMap₂ (𝟙 (f.1.1 ≫ g.1.1)) (tensorMap₂ (𝟙 (f.1.2 ≫ g.1.2)) (𝟙 (f.2 ≫ g.2))) ≫
        tensorMap₂ (𝟙 (f.1.1 ≫ g.1.1)) (relabel (interchange f.1.2 g.1.2 f.2 g.2)
          (interchange_src f.1.2 g.1.2 f.2 g.2) (interchange_tgt f.1.2 g.1.2 f.2 g.2)).hom ≫
        (relabel (interchange f.1.1 g.1.1 (tensorMap f.1.2 f.2) (tensorMap g.1.2 g.2))
          (interchange_src f.1.1 g.1.1 (tensorMap f.1.2 f.2) (tensorMap g.1.2 g.2))
          (interchange_tgt f.1.1 g.1.1 (tensorMap f.1.2 f.2) (tensorMap g.1.2 g.2))).hom).mat _ _ =
      (tensorMap₂ (relabel (interchange f.1.1 g.1.1 f.1.2 g.1.2)
          (interchange_src f.1.1 g.1.1 f.1.2 g.1.2) (interchange_tgt f.1.1 g.1.1 f.1.2 g.1.2)).hom
          (𝟙 (f.2 ≫ g.2)) ≫
        (relabel (interchange (tensorMap f.1.1 f.1.2) (tensorMap g.1.1 g.1.2) f.2 g.2)
          (interchange_src (tensorMap f.1.1 f.1.2) (tensorMap g.1.1 g.1.2) f.2 g.2)
          (interchange_tgt (tensorMap f.1.1 f.1.2) (tensorMap g.1.1 g.1.2) f.2 g.2)).hom).mat _ _
    simp only [id_eq_monoHom, monoIso_hom, Units.val_one, tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr
      ⟨fun e => Meet.ext ((Equiv.prodAssoc _ _ _).injective (congrArg Meet.fst e))
        ((Equiv.prodAssoc _ _ _).injective (congrArg Meet.snd e)),
      fun e => Meet.ext (congrArg (Equiv.prodAssoc _ _ _) (congrArg Meet.fst e))
        (congrArg (Equiv.prodAssoc _ _ _) (congrArg Meet.snd e))⟩
      (by simp only [mul_one])

variable (k G) in
/-- The associator. -/
noncomputable def tensorAssociator : TensorAssociator (GradedTwoVect k G) where
  tensor := tensor k G
  associator := IsReindexing.toEquivalence
    (e := fun P => Equiv.prodAssoc P.1.1.ι P.1.2.ι P.2.ι)
    (φ := fun f => Equiv.prodAssoc f.1.1.basis f.1.2.basis f.2.basis) (isReindexing_assoc k G)

variable (k G) in
/-- The unit `Vect`, in degree `1`. -/
@[implicit_reducible]
def unitObj : GradedTwoVect k G := ⟨Unit, fun _ => 1⟩

variable (k G) in
/-- The reindexing `(*, x) ↦ x`. -/
theorem isReindexing_leftUnit :
    IsReindexing ((Bicategory.Prod.sectR (unitObj k G) (GradedTwoVect k G)).toPseudofunctor.comp
      (tensor k G)) (Pseudofunctor.id (GradedTwoVect k G))
      (fun X => Equiv.punitProd X.ι)
      (fun f => Equiv.punitProd f.basis) := by
  refine ⟨fun X x => (one_mul _).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro _ _ _ _ η p q
    change η.mat p.2 q.2 = Hom₂.mat (𝟙 (𝟙 (unitObj k G))) p.1 q.1 * η.mat p.2 q.2
    exact ((congrArg (· * η.mat p.2 q.2)
      (if_pos (Subsingleton.elim (α := Unit) p.1 q.1))).trans (one_mul _)).symm
  · intro P p x
    change Hom₂.mat (𝟙 (𝟙 P)) _ _ =
      (tensorMap₂ (𝟙 (𝟙 (unitObj k G))) (𝟙 (𝟙 P)) ≫ (relabel (Equiv.refl _)
        (tensorId_src (unitObj k G) P) (tensorId_tgt (unitObj k G) P)).hom).mat _ _
    simp only [id_eq_monoHom, monoIso_hom, Units.val_one, tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr (Equiv.punitProd P.ι).injective.eq_iff (by simp only [mul_one])
  · intro _ _ _ f g p q h
    change Hom₂.mat (𝟙 (f ≫ g)) _ _ =
      (tensorMap₂ (ρ_ (𝟙 (unitObj k G))).inv (𝟙 (f ≫ g)) ≫
        (relabel (interchange (𝟙 (unitObj k G)) (𝟙 (unitObj k G)) f g)
          (interchange_src (𝟙 (unitObj k G)) (𝟙 (unitObj k G)) f g)
          (interchange_tgt (𝟙 (unitObj k G)) (𝟙 (unitObj k G)) f g)).hom).mat _ _
    simp only [id_eq_monoHom, rightUnitor_eq, monoIso_hom, monoIso_inv, inv_one, Units.val_one,
      tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr
      ⟨fun e => Meet.ext ((Equiv.punitProd _).injective (congrArg Meet.fst e))
        ((Equiv.punitProd _).injective (congrArg Meet.snd e)),
      fun e => Meet.ext (congrArg (Equiv.punitProd _) (congrArg Meet.fst e))
        (congrArg (Equiv.punitProd _) (congrArg Meet.snd e))⟩
      (by simp only [mul_one])

variable (k G) in
/-- The reindexing `(x, *) ↦ x`. -/
theorem isReindexing_rightUnit :
    IsReindexing ((Bicategory.Prod.sectL (GradedTwoVect k G) (unitObj k G)).toPseudofunctor.comp
      (tensor k G)) (Pseudofunctor.id (GradedTwoVect k G))
      (fun X => Equiv.prodPUnit X.ι)
      (fun f => Equiv.prodPUnit f.basis) := by
  refine ⟨fun X x => (mul_one _).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro _ _ _ _ η p q
    change η.mat p.1 q.1 = η.mat p.1 q.1 * Hom₂.mat (𝟙 (𝟙 (unitObj k G))) p.2 q.2
    exact ((congrArg (η.mat p.1 q.1 * ·)
      (if_pos (Subsingleton.elim (α := Unit) p.2 q.2))).trans (mul_one _)).symm
  · intro P p x
    change Hom₂.mat (𝟙 (𝟙 P)) _ _ =
      (tensorMap₂ (𝟙 (𝟙 P)) (𝟙 (𝟙 (unitObj k G))) ≫ (relabel (Equiv.refl _)
        (tensorId_src P (unitObj k G)) (tensorId_tgt P (unitObj k G))).hom).mat _ _
    simp only [id_eq_monoHom, monoIso_hom, Units.val_one, tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr (Equiv.prodPUnit P.ι).injective.eq_iff (by simp only [mul_one])
  · intro _ _ _ f g p q h
    change Hom₂.mat (𝟙 (f ≫ g)) _ _ =
      (tensorMap₂ (𝟙 (f ≫ g)) (λ_ (𝟙 (unitObj k G))).inv ≫
        (relabel (interchange f g (𝟙 (unitObj k G)) (𝟙 (unitObj k G)))
          (interchange_src f g (𝟙 (unitObj k G)) (𝟙 (unitObj k G)))
          (interchange_tgt f g (𝟙 (unitObj k G)) (𝟙 (unitObj k G)))).hom).mat _ _
    simp only [id_eq_monoHom, leftUnitor_eq, monoIso_hom, monoIso_inv, inv_one, Units.val_one,
      tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr
      ⟨fun e => Meet.ext ((Equiv.prodPUnit _).injective (congrArg Meet.fst e))
        ((Equiv.prodPUnit _).injective (congrArg Meet.snd e)),
      fun e => Meet.ext (congrArg (Equiv.prodPUnit _) (congrArg Meet.fst e))
        (congrArg (Equiv.prodPUnit _) (congrArg Meet.snd e))⟩
      (by simp only [mul_one])

variable (k G) in
/-- The unit with its unitors. -/
noncomputable def tensorUnit : TensorUnit (tensorAssociator k G) where
  unit := unitObj k G
  leftUnitor := IsReindexing.toEquivalence (e := fun X => Equiv.punitProd X.ι)
    (φ := fun f => Equiv.punitProd f.basis) (isReindexing_leftUnit k G)
  rightUnitor := IsReindexing.toEquivalence (e := fun X => Equiv.prodPUnit X.ι)
    (φ := fun f => Equiv.prodPUnit f.basis) (isReindexing_rightUnit k G)

/-! ### The rules of calculation with the tensor product -/

section TensorRules

variable {A B C D A' B' C' D' A'' B'' : GradedTwoVect k G}

/-- The tensor product of two 2-morphisms. -/
noncomputable abbrev tensor₂ {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorAssociator k G).tensorHom f g ⟶ (tensorAssociator k G).tensorHom f' g' :=
  (tensorAssociator k G).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)

/-- A pair of bijections of bases, on the tensor product. -/
noncomputable def pairEquiv {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) :
    ((tensorAssociator k G).tensorHom f g).basis ≃ ((tensorAssociator k G).tensorHom f' g').basis :=
  e.prodCongr e'

theorem pairEquiv_src {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) (hs : ∀ b, f'.src (e b) = f.src b)
    (hs' : ∀ b, g'.src (e' b) = g.src b) :
    ∀ b, ((tensorAssociator k G).tensorHom f' g').src (pairEquiv e e' b) =
      ((tensorAssociator k G).tensorHom f g).src b :=
  fun b => Prod.ext (hs b.1) (hs' b.2)

theorem pairEquiv_tgt {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) (ht : ∀ b, f'.tgt (e b) = f.tgt b)
    (ht' : ∀ b, g'.tgt (e' b) = g.tgt b) :
    ∀ b, ((tensorAssociator k G).tensorHom f' g').tgt (pairEquiv e e' b) =
      ((tensorAssociator k G).tensorHom f g).tgt b :=
  fun b => Prod.ext (ht b.1) (ht' b.2)

theorem tensor₂_monoHom {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e : f.basis ≃ f'.basis)
    (e' : g.basis ≃ g'.basis) (c : f.basis → k) (c' : g.basis → k) (hs ht hs' ht') :
    tensor₂ (monoHom e c hs ht) (monoHom e' c' hs' ht') =
      monoHom (pairEquiv e e') (fun b => c b.1 * c' b.2) (pairEquiv_src e e' hs hs')
        (pairEquiv_tgt e e' ht ht') :=
  tensorMap₂_monoHom e e' c c' hs ht hs' ht'

theorem tensorHomIso_hom {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    ((tensorAssociator k G).tensorHomIso e₁ e₂).hom = tensor₂ e₁.hom e₂.hom :=
  rfl

theorem tensorHomIso_inv {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    ((tensorAssociator k G).tensorHomIso e₁ e₂).inv = tensor₂ e₁.inv e₂.inv :=
  rfl

/-- The bijection of bases of the tensorator. -/
noncomputable def tensoratorEquiv (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    ((tensorAssociator k G).tensor.map (f ×ₘ g) ≫
        (tensorAssociator k G).tensor.map (f' ×ₘ g')).basis ≃
      ((tensorAssociator k G).tensor.map ((f ≫ f') ×ₘ (g ≫ g'))).basis :=
  (interchange f f' g g').symm

theorem tensoratorEquiv_src (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    ∀ p, ((tensorAssociator k G).tensor.map ((f ≫ f') ×ₘ (g ≫ g'))).src
        (tensoratorEquiv f f' g g' p) =
      ((tensorAssociator k G).tensor.map (f ×ₘ g) ≫
        (tensorAssociator k G).tensor.map (f' ×ₘ g')).src p :=
  fun _ => rfl

theorem tensoratorEquiv_tgt (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    ∀ p, ((tensorAssociator k G).tensor.map ((f ≫ f') ×ₘ (g ≫ g'))).tgt
        (tensoratorEquiv f f' g g' p) =
      ((tensorAssociator k G).tensor.map (f ×ₘ g) ≫
        (tensorAssociator k G).tensor.map (f' ×ₘ g')).tgt p :=
  fun _ => rfl

theorem tensorator_eq (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    tensorator (tensorAssociator k G).tensor f f' g g' =
      relabel (tensoratorEquiv f f' g g') (tensoratorEquiv_src f f' g g')
        (tensoratorEquiv_tgt f f' g g') := by
  apply Iso.ext
  change (relabel (interchange f f' g g') (interchange_src f f' g g')
    (interchange_tgt f f' g g')).inv = _
  rw [monoIso_inv, monoIso_hom]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

/-- The bijection of bases of the unit constraint of `⊗`. -/
noncomputable def tensorIdEquiv (A B : GradedTwoVect k G) :
    ((tensorAssociator k G).tensorHom (𝟙 A) (𝟙 B)).basis ≃
      (idHom ((tensorAssociator k G).tensorObj A B)).basis :=
  Equiv.refl _

theorem tensorIdEquiv_src (A B : GradedTwoVect k G) :
    ∀ p, Hom.src (idHom ((tensorAssociator k G).tensorObj A B)) (tensorIdEquiv A B p) =
      ((tensorAssociator k G).tensorHom (𝟙 A) (𝟙 B)).src p :=
  fun _ => rfl

theorem tensorIdEquiv_tgt (A B : GradedTwoVect k G) :
    ∀ p, Hom.tgt (idHom ((tensorAssociator k G).tensorObj A B)) (tensorIdEquiv A B p) =
      ((tensorAssociator k G).tensorHom (𝟙 A) (𝟙 B)).tgt p :=
  fun _ => rfl

theorem tensorIdIso_eq (A B : GradedTwoVect k G) :
    (tensorAssociator k G).tensorIdIso A B =
      relabel (f := (tensorAssociator k G).tensorHom (𝟙 A) (𝟙 B))
        (g := 𝟙 ((tensorAssociator k G).tensorObj A B)) (tensorIdEquiv A B)
        (tensorIdEquiv_src A B) (tensorIdEquiv_tgt A B) :=
  rfl

/-- The bijection of bases of a naturality square of the associator. -/
noncomputable def assocNatEquiv (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ((tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h ≫
        (tensorAssociator k G).assocApp A' B' C').basis ≃
      ((tensorAssociator k G).assocApp A B C ≫
        (tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h)).basis :=
  (isReindexing_assoc k G).squareEquiv ((f ×ₘ g) ×ₘ h)

theorem assocNatEquiv_src (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ∀ p, ((tensorAssociator k G).assocApp A B C ≫
        (tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h)).src
        (assocNatEquiv f g h p) =
      ((tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h ≫
        (tensorAssociator k G).assocApp A' B' C').src p :=
  fun _ => rfl

theorem assocNatEquiv_tgt (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ∀ p, ((tensorAssociator k G).assocApp A B C ≫
        (tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h)).tgt
        (assocNatEquiv f g h p) =
      ((tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h ≫
        (tensorAssociator k G).assocApp A' B' C').tgt p :=
  (isReindexing_assoc k G).squareEquiv_tgt ((f ×ₘ g) ×ₘ h)

theorem assocNat_eq (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (tensorAssociator k G).assocNat f g h =
      relabel (assocNatEquiv f g h) (assocNatEquiv_src f g h) (assocNatEquiv_tgt f g h) :=
  rfl

end TensorRules

/-! ### The pentagonator -/

/-- The four degrees of a quadruple of summands. -/
def quadDeg (A B C D : GradedTwoVect k G) (x : ((A.ι × B.ι) × C.ι) × D.ι) : Fin 4 → G :=
  ![A.deg x.1.1.1, B.deg x.1.1.2, C.deg x.1.2, D.deg x.2]

/-- The long side of the pentagon. -/
noncomputable abbrev pentagonSource (A B C D : GradedTwoVect k G) :=
  (tensorAssociator k G).tensorHom ((tensorAssociator k G).assocApp A B C) (𝟙 D) ≫
    (tensorAssociator k G).assocApp A ((tensorAssociator k G).tensorObj B C) D ≫
      (tensorAssociator k G).tensorHom (𝟙 A) ((tensorAssociator k G).assocApp B C D)

/-- The short side of the pentagon. -/
noncomputable abbrev pentagonTarget (A B C D : GradedTwoVect k G) :=
  (tensorAssociator k G).assocApp ((tensorAssociator k G).tensorObj A B) C D ≫
    (tensorAssociator k G).assocApp A B ((tensorAssociator k G).tensorObj C D)

/-- The bijection of bases of the two sides of the pentagon. -/
noncomputable def pentagonEquiv (A B C D : GradedTwoVect k G) :
    (pentagonSource A B C D).basis ≃ (pentagonTarget A B C D).basis where
  toFun p := Meet.mk p.fst (Equiv.prodAssoc _ _ _ p.fst) rfl
  invFun q := Meet.mk q.fst (Meet.mk (Equiv.prodAssoc _ _ _ q.fst.1, q.fst.2)
    (Equiv.prodAssoc _ _ _ (Equiv.prodAssoc _ _ _ q.fst.1, q.fst.2)) rfl) rfl
  left_inv p := Meet.ext rfl (Meet.ext p.meet
    ((congrArg (Equiv.prodAssoc _ _ _) p.meet).trans p.snd.meet))
  right_inv q := Meet.ext rfl q.meet

theorem pentagonEquiv_src (A B C D : GradedTwoVect k G) :
    ∀ p, (pentagonTarget A B C D).src (pentagonEquiv A B C D p) =
      (pentagonSource A B C D).src p :=
  fun _ => rfl

theorem pentagonEquiv_tgt (A B C D : GradedTwoVect k G) :
    ∀ p, (pentagonTarget A B C D).tgt (pentagonEquiv A B C D p) =
      (pentagonSource A B C D).tgt p :=
  fun p => congrArg (Prod.map id (Equiv.prodAssoc B.ι C.ι D.ι))
    ((congrArg (Equiv.prodAssoc A.ι (B.ι × C.ι) D.ι) p.meet).trans p.snd.meet)

theorem quadDeg_map {A B C D A' B' C' D' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') (l : D ⟶ D') (p : ((f.basis × g.basis) × h.basis) × l.basis) :
    quadDeg A' B' C' D' (((f.tgt p.1.1.1, g.tgt p.1.1.2), h.tgt p.1.2), l.tgt p.2) =
      quadDeg A B C D (((f.src p.1.1.1, g.src p.1.1.2), h.src p.1.2), l.src p.2) := by
  funext i
  fin_cases i
  · exact deg_eq f p.1.1.1
  · exact deg_eq g p.1.1.2
  · exact deg_eq h p.1.2
  · exact deg_eq l p.2

/-- The pentagonator of the twisting by a function `ω` of four degrees: on summands of degrees
`a`, `b`, `c`, `d` it relabels the one basis vector and multiplies it by `ω (a, b, c, d)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.42
Convention: this is the pentagonator of `2Vect^ω(G, 1)` alone (`π₂` trivial); it goes from the composite of three associators to the composite of two; it is defined and natural for every monoid `G` and function `ω`, the cocycle equation being the associahedron axiom, which `monoidal` adds. -/
noncomputable def pentagonator (ω : (Fin 4 → G) → kˣ) : Pentagonator (tensorAssociator k G) where
  app A B C D := monoIso (pentagonEquiv A B C D) (fun p => ω (quadDeg A B C D p.fst))
    (pentagonEquiv_src A B C D) (pentagonEquiv_tgt A B C D)
  naturality {A B C D A' B' C' D'} f g h l := by
    simp only [TensorAssociator.pentagonTargetNat, TensorAssociator.pentagonSourceNat, pasteNat,
      TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    refine monoHom_congr (fun p => ?_) (fun p => ?_)
    · rfl
    · simp only [Units.val_one, inv_one, one_mul, mul_one]
      refine congrArg (fun z => ((ω z : kˣ) : k)) ?_
      have hp : _ = p.snd.fst := p.meet
      rw [← hp]
      exact quadDeg_map f g h l p.fst

/-! ### The two-unitors -/

section Units

variable {A B A' B' : GradedTwoVect k G}

/-- The bijection of bases of a naturality square of the left unitor. -/
noncomputable def lNatEquiv (x : A ⟶ A') :
    ((tensorAssociator k G).tensorHom (𝟙 (tensorUnit k G).unit) x ≫
        (tensorUnit k G).lApp A').basis ≃
      ((tensorUnit k G).lApp A ≫ x).basis :=
  (isReindexing_leftUnit k G).squareEquiv x

theorem lNatEquiv_src (x : A ⟶ A') :
    ∀ p, ((tensorUnit k G).lApp A ≫ x).src (lNatEquiv x p) =
      ((tensorAssociator k G).tensorHom (𝟙 (tensorUnit k G).unit) x ≫
        (tensorUnit k G).lApp A').src p :=
  fun _ => rfl

theorem lNatEquiv_tgt (x : A ⟶ A') :
    ∀ p, ((tensorUnit k G).lApp A ≫ x).tgt (lNatEquiv x p) =
      ((tensorAssociator k G).tensorHom (𝟙 (tensorUnit k G).unit) x ≫
        (tensorUnit k G).lApp A').tgt p :=
  (isReindexing_leftUnit k G).squareEquiv_tgt x

theorem lNat_eq (x : A ⟶ A') :
    (tensorUnit k G).lNat x = relabel (lNatEquiv x) (lNatEquiv_src x) (lNatEquiv_tgt x) :=
  rfl

/-- The bijection of bases of a naturality square of the right unitor. -/
noncomputable def rNatEquiv (x : A ⟶ A') :
    ((tensorAssociator k G).tensorHom x (𝟙 (tensorUnit k G).unit) ≫
        (tensorUnit k G).rApp A').basis ≃
      ((tensorUnit k G).rApp A ≫ x).basis :=
  (isReindexing_rightUnit k G).squareEquiv x

theorem rNatEquiv_src (x : A ⟶ A') :
    ∀ p, ((tensorUnit k G).rApp A ≫ x).src (rNatEquiv x p) =
      ((tensorAssociator k G).tensorHom x (𝟙 (tensorUnit k G).unit) ≫
        (tensorUnit k G).rApp A').src p :=
  fun _ => rfl

theorem rNatEquiv_tgt (x : A ⟶ A') :
    ∀ p, ((tensorUnit k G).rApp A ≫ x).tgt (rNatEquiv x p) =
      ((tensorAssociator k G).tensorHom x (𝟙 (tensorUnit k G).unit) ≫
        (tensorUnit k G).rApp A').tgt p :=
  (isReindexing_rightUnit k G).squareEquiv_tgt x

theorem rNat_eq (x : A ⟶ A') :
    (tensorUnit k G).rNat x = relabel (rNatEquiv x) (rNatEquiv_src x) (rNatEquiv_tgt x) :=
  rfl

variable (A B)

/-- The bijection of bases of `λ_{A,B}`. -/
noncomputable def lambdaEquiv :
    ((tensorAssociator k G).tensorHom ((tensorUnit k G).lApp A) (𝟙 B)).basis ≃
      ((tensorAssociator k G).assocApp (tensorUnit k G).unit A B ≫
        (tensorUnit k G).lApp ((tensorAssociator k G).tensorObj A B)).basis where
  toFun p := Meet.mk p (Equiv.prodAssoc _ _ _ p) rfl
  invFun q := q.fst
  left_inv _ := rfl
  right_inv q := Meet.ext rfl q.meet

theorem lambdaEquiv_src :
    ∀ p, ((tensorAssociator k G).assocApp (tensorUnit k G).unit A B ≫
        (tensorUnit k G).lApp ((tensorAssociator k G).tensorObj A B)).src (lambdaEquiv A B p) =
      ((tensorAssociator k G).tensorHom ((tensorUnit k G).lApp A) (𝟙 B)).src p :=
  fun _ => rfl

theorem lambdaEquiv_tgt :
    ∀ p, ((tensorAssociator k G).assocApp (tensorUnit k G).unit A B ≫
        (tensorUnit k G).lApp ((tensorAssociator k G).tensorObj A B)).tgt (lambdaEquiv A B p) =
      ((tensorAssociator k G).tensorHom ((tensorUnit k G).lApp A) (𝟙 B)).tgt p :=
  fun _ => rfl

/-- The bijection of bases of `μ_{A,B}`. -/
noncomputable def muEquiv :
    ((tensorAssociator k G).tensorHom ((tensorUnit k G).rApp A) (𝟙 B)).basis ≃
      ((tensorAssociator k G).assocApp A (tensorUnit k G).unit B ≫
        (tensorAssociator k G).tensorHom (𝟙 A) ((tensorUnit k G).lApp B)).basis where
  toFun p := Meet.mk p (Equiv.prodAssoc _ _ _ p) rfl
  invFun q := q.fst
  left_inv _ := rfl
  right_inv q := Meet.ext rfl q.meet

theorem muEquiv_src :
    ∀ p, ((tensorAssociator k G).assocApp A (tensorUnit k G).unit B ≫
        (tensorAssociator k G).tensorHom (𝟙 A) ((tensorUnit k G).lApp B)).src (muEquiv A B p) =
      ((tensorAssociator k G).tensorHom ((tensorUnit k G).rApp A) (𝟙 B)).src p :=
  fun _ => rfl

theorem muEquiv_tgt :
    ∀ p, ((tensorAssociator k G).assocApp A (tensorUnit k G).unit B ≫
        (tensorAssociator k G).tensorHom (𝟙 A) ((tensorUnit k G).lApp B)).tgt (muEquiv A B p) =
      ((tensorAssociator k G).tensorHom ((tensorUnit k G).rApp A) (𝟙 B)).tgt p :=
  fun _ => rfl

/-- The bijection of bases of `ρ_{A,B}`. -/
noncomputable def rhoEquiv :
    ((tensorUnit k G).rApp ((tensorAssociator k G).tensorObj A B)).basis ≃
      ((tensorAssociator k G).assocApp A B (tensorUnit k G).unit ≫
        (tensorAssociator k G).tensorHom (𝟙 A) ((tensorUnit k G).rApp B)).basis where
  toFun p := Meet.mk p (Equiv.prodAssoc _ _ _ p) rfl
  invFun q := q.fst
  left_inv _ := rfl
  right_inv q := Meet.ext rfl q.meet

theorem rhoEquiv_src :
    ∀ p, ((tensorAssociator k G).assocApp A B (tensorUnit k G).unit ≫
        (tensorAssociator k G).tensorHom (𝟙 A) ((tensorUnit k G).rApp B)).src (rhoEquiv A B p) =
      ((tensorUnit k G).rApp ((tensorAssociator k G).tensorObj A B)).src p :=
  fun _ => rfl

theorem rhoEquiv_tgt :
    ∀ p, ((tensorAssociator k G).assocApp A B (tensorUnit k G).unit ≫
        (tensorAssociator k G).tensorHom (𝟙 A) ((tensorUnit k G).rApp B)).tgt (rhoEquiv A B p) =
      ((tensorUnit k G).rApp ((tensorAssociator k G).tensorObj A B)).tgt p :=
  fun _ => rfl

variable (k G) in
/-- The two-unitors, with coefficient `1`. -/
noncomputable def twoUnitors : TwoUnitors (tensorUnit k G) where
  lambda A B := relabel (lambdaEquiv A B) (lambdaEquiv_src A B) (lambdaEquiv_tgt A B)
  lambda_naturality f g := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      lNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  mu A B := relabel (muEquiv A B) (muEquiv_src A B) (muEquiv_tgt A B)
  mu_naturality f g := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      lNat_eq, rNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  rho A B := relabel (rhoEquiv A B) (rhoEquiv_src A B) (rhoEquiv_tgt A B)
  rho_naturality f g := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      rNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

end Units

/-- The 4-cocycle equation is the associahedron axiom. -/
theorem pentagonator_associahedron (ω : (Fin 4 → G) → kˣ)
    (hω : ∀ a b c d e : G, ω ![a, b, c, d] * ω ![a, b, c * d, e] * ω ![a * b, c, d, e] =
      ω ![b, c, d, e] * ω ![a, b * c, d, e] * ω ![a, b, c, d * e]) :
    (pentagonator ω).Associahedron := by
  intro A B C D E
  simp only [TensorAssociator.tensorIso3, bicategoricalComp, BicategoricalCoherence.iso,
    pentagonator, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorIdIso_eq, tensorator_eq, assocNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, id_eq_monoHom,
    whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
  refine monoHom_congr_of_injective
    (injective_src_comp (injective_src_comp Function.injective_id Function.injective_id)
      Function.injective_id) (fun p => ?_)
  obtain ⟨⟨⟨⟨x, ⟨⟨y₁, y₂⟩, h₂⟩⟩, h₁⟩, ⟨⟨z₀, ⟨⟨z₁, z₂⟩, h₅⟩⟩, h₄⟩⟩, h₃⟩ := p
  dsimp only at h₁ h₂ h₃ h₄ h₅
  have e₁ : _ = y₁ := h₁
  subst e₁
  have e₂ : _ = y₂ := h₂
  subst e₂
  have e₃ : _ = z₀ := h₃
  subst e₃
  have e₄ : _ = z₁ := h₄
  subst e₄
  have e₅ : _ = z₂ := h₅
  subst e₅
  simp only [Units.val_one, inv_one, one_mul, mul_one]
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := x
  have hc := congrArg Units.val (hω (A.deg a) (B.deg b) (C.deg c) (D.deg d) (E.deg e))
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc] at hc
  exact hc

/-- The axiom (SM2.i) holds for a normalised cochain `ω`. -/
theorem twoUnitors_unitPrism₂ (ω : (Fin 4 → G) → kˣ) (hω : ∀ g : Fin 4 → G, (∃ i, g i = 1) → ω g = 1) :
    (twoUnitors k G).UnitPrism₂ (pentagonator ω) := by
  intro A C D
  simp only [bicategoricalComp, BicategoricalCoherence.iso, pentagonator, twoUnitors,
    TwoUnitors.leftApp, TwoUnitors.middleApp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorIdIso_eq,
    tensorator_eq, assocNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq,
    id_eq_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  refine monoHom_congr_of_injective
    (injective_src_comp Function.injective_id Function.injective_id) (fun p => ?_)
  simp only [Units.val_one, inv_one, one_mul, mul_one]
  exact (congrArg Units.val (hω _ ⟨1, rfl⟩)).trans Units.val_one

/-- The axiom (SM2.ii) holds for a normalised cochain `ω`. -/
theorem twoUnitors_unitPrism₃ (ω : (Fin 4 → G) → kˣ) (hω : ∀ g : Fin 4 → G, (∃ i, g i = 1) → ω g = 1) :
    (twoUnitors k G).UnitPrism₃ (pentagonator ω) := by
  intro A B D
  simp only [bicategoricalComp, BicategoricalCoherence.iso, pentagonator, twoUnitors,
    TwoUnitors.middleApp, TwoUnitors.rightApp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorIdIso_eq,
    tensorator_eq, assocNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq,
    id_eq_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp]
  refine monoHom_congr_of_injective
    (injective_src_comp (injective_src_comp Function.injective_id Function.injective_id)
      Function.injective_id) (fun p => ?_)
  simp only [Units.val_one, inv_one, one_mul, mul_one]
  exact (congrArg Units.val (hω _ ⟨2, rfl⟩)).trans Units.val_one

/-! ### The monoidal 2-category -/

section Twisted

variable {G : Type v} [Group G]

/-- The monoidal 2-category `2Vect_G^ω` of `ω`-twisted `G`-graded 2-vector spaces: the tensor
product is graded convolution, the unit is `Vect` in degree `1`, the associator and the unitors
relabel the summands, and the pentagonator on summands of degrees `a`, `b`, `c`, `d` is
multiplication by `ω (a, b, c, d)`.

See more: dhjnppry-classification-fusion-2 p.7
See more: douglas-reutter-fusion-2-categories-4-manifolds p.41, douglas-reutter-fusion-2-categories-4-manifolds p.42
See more: johnson-freyd-classification-topological-orders p.29
Convention: this is `2Vect^π_G` of a group `G`, as in the classification and the bosonic theorem: the sources' construction for a 2-group at trivial `π₂`, not for other 2-groups. `G` any group, `k` any field; `ω` is normalised and multiplies the pentagonator from three associators to two; in coordinates. -/
noncomputable def monoidal (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    MonoidalBicategory (GradedTwoVect k G) where
  toTensorAssociator := tensorAssociator k G
  pentagonator := pentagonator ω
  associahedron := pentagonator_associahedron ω hω.cocycle_eq
  tensorUnit := tensorUnit k G
  twoUnitors := twoUnitors k G
  unitPrism₂ := twoUnitors_unitPrism₂ ω hω.apply_eq_one
  unitPrism₃ := twoUnitors_unitPrism₃ ω hω.apply_eq_one

/-- The tensor product of `2Vect_G^ω` is linear in each variable on 2-morphisms. -/
theorem monoidal_isLinear (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    (monoidal ω hω).IsLinear k where
  toLocallyLinear := inferInstance
  map₂_add_smul_right η θ θ' c := by
    ext p q
    change η.mat p.1 q.1 * (θ + c • θ').mat p.2 q.2 =
      η.mat p.1 q.1 * θ.mat p.2 q.2 + c * (η.mat p.1 q.1 * θ'.mat p.2 q.2)
    simp only [add_mat, smul_mat]
    ring
  map₂_add_smul_left η η' θ c := by
    ext p q
    change (η + c • η').mat p.1 q.1 * θ.mat p.2 q.2 =
      η.mat p.1 q.1 * θ.mat p.2 q.2 + c * (η'.mat p.1 q.1 * θ.mat p.2 q.2)
    simp only [add_mat, smul_mat]
    ring

end Twisted

end GradedTwoVect

end HigherFusion

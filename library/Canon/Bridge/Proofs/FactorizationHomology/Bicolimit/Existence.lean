import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Universal

/-!
# Bicolimits of small diagrams of presentable linear categories

Every pseudofunctor from a small category to presentable linear categories has a bicolimit.  The
apex is presented on small dense families of generators of the values, closed under the arrows,
with the canonical arrows between a generator and its image inverted.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable

/-- The two ways of comparing along a composite of arrows agree. -/
theorem natIso_comp_square {C C' T : Type*} [Category C] [Category C'] [Category T] (s : C ⥤ C')
    (Y : T ⥤ C') {p₀ p₁ p₂ : T} {A : p₀ ⟶ p₁} {A' : p₁ ⟶ p₂} {z z' zc zd : C}
    {mc : z ⟶ z'} {ga : z' ⟶ zc} {a' : zc ⟶ zd} {v x xc : C'} {sa : x ⟶ xc}
    {νfg : s.obj z ⟶ v} {νf : x ⟶ v} {νgx : s.obj z' ⟶ x} {νgc : s.obj zc ⟶ xc}
    {ib : v ⟶ Y.obj p₀} {ic : xc ⟶ Y.obj p₁} {id' : s.obj zd ⟶ Y.obj p₂}
    (h : νfg ≫ ib ≫ Y.map (A ≫ A') = s.map (mc ≫ ga ≫ a') ≫ id')
    (h₁ : νf ≫ ib ≫ Y.map A = sa ≫ ic) (h₂ : νgc ≫ ic ≫ Y.map A' = s.map a' ≫ id')
    (h₃ : s.map ga ≫ νgc = νgx ≫ sa) :
    ((νfg ≫ ib) ≫ Y.map A) ≫ Y.map A' =
      (((s.map mc ≫ νgx ≫ νf) ≫ ib) ≫ Y.map A) ≫ Y.map A' := by
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [h, reassoc_of% h₁, ← reassoc_of% h₃, h₂]

/-- A comparison built from a chosen image computes all arrows out of the object. -/
theorem key_square {C C' : Type*} [Category C] [Category C'] (s : C ⥤ C') {z zc zd : C}
    {v y₀ y₁ y₂ : C'} (e : z ≅ zc) (icc : s.obj zc ≅ y₁) (icd : s.obj zd ⟶ y₂) (ib : v ≅ y₀)
    (A : y₀ ⟶ y₁) (hA : IsIso A) {V : y₁ ⟶ y₂} (u : z ⟶ zd)
    (hι : s.map (e.inv ≫ u) ≫ icd = icc.hom ≫ V) :
    (s.mapIso e ≪≫ icc ≪≫ (asIso A).symm ≪≫ ib.symm).hom ≫ ib.hom ≫ A ≫ V =
      s.map u ≫ icd := by
  rw [Functor.map_comp, Category.assoc, ← cancel_epi (s.map e.hom),
    ← Functor.map_comp_assoc, Iso.hom_inv_id, s.map_id, Category.id_comp] at hι
  rw [hι]
  simp

/-- Comparisons which compute all arrows are natural. -/
theorem nat_square {C C' : Type*} [Category C] [Category C'] (s : C ⥤ C') {z z' zc : C}
    {x x' y₀ y₀' y₁ : C'} {w' : z ⟶ z'} {e' : z' ⟶ zc} {α : s.obj z ⟶ x} {α' : s.obj z' ⟶ x'}
    {t : x ⟶ x'} {ib : x ⟶ y₀} (ib' : x' ≅ y₀') {ic : s.obj zc ⟶ y₁} {V : y₀ ⟶ y₀'}
    {A' : y₀' ⟶ y₁} (hA' : IsIso A') {A'' : y₀ ⟶ y₁}
    (h₁ : α' ≫ ib'.hom ≫ A' = s.map e' ≫ ic) (h₂ : α ≫ ib ≫ A'' = s.map (w' ≫ e') ≫ ic)
    (hA : A'' = V ≫ A') (hv : t ≫ ib'.hom = ib ≫ V) : s.map w' ≫ α' = α ≫ t := by
  subst hA
  rw [← cancel_mono ib'.hom, ← cancel_mono A']
  simp only [Category.assoc, h₁, reassoc_of% hv, h₂, Functor.map_comp]

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  (F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k)

section

variable {F} {B : J → Type w} {obj : ∀ j, B j → (F.obj ⟨j⟩).carrier}
  [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full]
  [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful]
  {D : PresentableLinearCategory.{w, w, w + 1} k} (y : Localised obj ⥤ D.carrier)
  {σ : ∀ j, F.obj ⟨j⟩ ⟶ D} (ι : ∀ j, inducedFunctor (obj j) ⋙ (σ j).functor ≅ genMap obj y j)

/-- The isomorphism of the functors on the apex at an arrow is determined by the arrows between
the chosen objects, and exists as soon as these are closed under the arrows of the diagram. -/
theorem exists_natIso
    (hpush : ∀ {i j : J} (f : i ⟶ j) (b : B i),
      ∃ c : B j, Nonempty ((push F f).obj (obj i b) ≅ obj j c))
    {i j : J} (f : i ⟶ j) :
    ∃ ν : push F f ⋙ (σ j).functor ≅ (σ i).functor,
      ∀ (b : B i) (c : B j) (u : (push F f).obj (obj i b) ⟶ obj j c),
        ν.hom.app (obj i b) ≫ (ι i).hom.app b ≫
            y.map ((cocartesian obj).Q.map (totalArrow obj f u)) =
          (σ j).functor.map u ≫ (ι j).hom.app c := by
  let Y : Total obj ⥤ D.carrier := (cocartesian obj).Q ⋙ y
  choose c a using fun b => hpush f b
  let e (b : B i) := (a b).some
  have hY (b : B i) : IsIso (Y.map (totalArrow obj f (e b).hom)) :=
    @Functor.map_isIso _ _ _ _ _ _ y _ (isIso_Q_totalArrow obj f (e b))
  let α (b : B i) : (σ j).functor.obj ((push F f).obj (obj i b)) ≅ (σ i).functor.obj (obj i b) :=
    (σ j).functor.mapIso (e b) ≪≫ (ι j).app (c b) ≪≫
      (@asIso _ _ _ _ _ (hY b)).symm ≪≫ ((ι i).app b).symm
  have key (b : B i) (d : B j) (u : (push F f).obj (obj i b) ⟶ obj j d) :
      (α b).hom ≫ (ι i).hom.app b ≫ Y.map (totalArrow obj f u) =
        (σ j).functor.map u ≫ (ι j).hom.app d := by
    have hu : totalArrow obj f u = totalArrow obj f (e b).hom ≫
        (genTotal obj j).map (InducedCategory.homMk ((e b).inv ≫ u)) :=
      ((totalArrow_comp_genTotal_map obj f (e b).hom _).trans
        (congrArg (totalArrow obj f) ((e b).hom_inv_id_assoc u))).symm
    have hι : (σ j).functor.map ((e b).inv ≫ u) ≫ (ι j).hom.app d =
        (ι j).hom.app (c b) ≫
          Y.map ((genTotal obj j).map (InducedCategory.homMk ((e b).inv ≫ u))) :=
      (ι j).hom.naturality (InducedCategory.homMk ((e b).inv ≫ u))
    exact (congrArg (fun z => (α b).hom ≫ (ι i).hom.app b ≫ z)
      ((congrArg Y.map hu).trans (Y.map_comp _ _))).trans
        (key_square (σ j).functor (e b) ((ι j).app (c b)) _ ((ι i).app b) _ (hY b) u hι)
  have hnat {b b' : Gen obj i} (v : b ⟶ b') :
      (σ j).functor.map ((push F f).map v.hom) ≫ (α b').hom =
        (α b).hom ≫ (σ i).functor.map v.hom :=
    nat_square (σ j).functor ((ι i).app b') (hY b') (key b' (c b') (e b').hom)
      (key b (c b') ((push F f).map v.hom ≫ (e b').hom))
      ((congrArg Y.map (genTotal_map_comp_totalArrow obj f v (e b').hom).symm).trans
        (Y.map_comp _ _))
      ((ι i).hom.naturality v)
  have := (F.map f.toLoc).additive
  have := (F.map f.toLoc).linear
  have := (F.map f.toLoc).preservesColimits
  have := (σ j).additive
  have := (σ j).linear
  have := (σ j).preservesColimits
  have := (σ i).additive
  have := (σ i).linear
  have := (σ i).preservesColimits
  obtain ⟨ν, hν⟩ := exists_iso_of_restriction k (inducedFunctor (obj i))
    (A := push F f ⋙ (σ j).functor) (A' := (σ i).functor) (NatIso.ofComponents α hnat)
  exact ⟨ν, fun b d u => (congrArg (· ≫ _) (hν b)).trans (key b d u)⟩

end

/-- Small dense families of objects, closed under the arrows of the diagram. -/
theorem exists_generators :
    ∃ (B : J → Type w) (obj : ∀ j, B j → (F.obj ⟨j⟩).carrier),
      (∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full) ∧
        (∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful) ∧
          ∀ {i j : J} (f : i ⟶ j) (b : B i),
            ∃ c : B j, Nonempty ((push F f).obj (obj i b) ≅ obj j c) := by
  choose κ _ _ ℬ _ g _ _ hdense _ using fun i : J =>
    Canon.exists_dense_generator (F.obj ⟨i⟩).carrier
  let B (j : J) : Type w := Σ i : J, (i ⟶ j) × ℬ i
  let obj (j : J) (b : B j) : (F.obj ⟨j⟩).carrier := (push F b.2.1).obj ((g b.1).obj b.2.2)
  have hd (j : J) : (inducedFunctor (obj j)).IsDense :=
    have := hdense j
    Canon.isDense_of_contains (g j) (inducedFunctor (obj j))
      fun b => ⟨⟨j, 𝟙 j, b⟩, ⟨(pushId F j).app _⟩⟩
  exact ⟨B, obj, fun j => inferInstance, fun j => inferInstance,
    fun {i j} f b => ⟨⟨b.1, b.2.1 ≫ f, b.2.2⟩, ⟨((pushComp F b.2.1 f).app _).symm⟩⟩⟩

variable {F} in
/-- Dense small families of objects, closed under the arrows of the diagram, present a cocone. -/
theorem exists_isPresented {B : J → Type w} (obj : ∀ j, B j → (F.obj ⟨j⟩).carrier)
    [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full]
    [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful]
    (hpush : ∀ {i j : J} (f : i ⟶ j) (b : B i),
      ∃ c : B j, Nonempty ((push F f).obj (obj i b) ≅ obj j c)) :
    ∃ (D : PresentableLinearCategory.{w, w, w + 1} k) (y : Localised obj ⥤ D.carrier)
      (σ : F ⟶ constPseudofunctor (LocallyDiscrete J) D), IsPresented obj y σ := by
  obtain ⟨P, _, _, _, _, y, hyFull, hyFaith, hy⟩ := exists_linearPresentation_family k
    (fun j => inducedFunctor (obj j)) (fun j => genTotal obj j ⋙ (cocartesian obj).Q)
  let D : PresentableLinearCategory.{w, w, w + 1} k := { carrier := P }
  have hext (j : J) : ∃ G : (F.obj ⟨j⟩).carrier ⥤ P, Canon.IsCocontinuousLinear k G ∧
      G.IsLeftAdjoint ∧ Nonempty (inducedFunctor (obj j) ⋙ G ≅ genMap obj y j) := by
    have := hasColimitsOfSize_of_isLocallyPresentable P
    have := hasColimitsOfSize_of_isLocallyPresentable (F.obj ⟨j⟩).carrier
    exact Canon.exists_linearExtension (k := k) (genMap obj y j)
      fun l => (hy _).1 ⟨l, ⟨Iso.refl _⟩⟩ j
  choose G hG _ hι using hext
  let σ (j : J) : F.obj ⟨j⟩ ⟶ D :=
    { functor := G j, additive := (hG j).additive, linear := (hG j).linear,
      preservesColimits := (hG j).preservesColimits }
  let ι (j : J) : inducedFunctor (obj j) ⋙ (σ j).functor ≅ genMap obj y j := (hι j).some
  choose ν hν using fun {i j : J} (f : i ⟶ j) =>
    exists_natIso (D := D) y ι (fun f b => hpush f b) f
  have hid (i : J) (X : (F.obj ⟨i⟩).carrier) :
      (ν (𝟙 i)).hom.app X = (σ i).functor.map ((pushId F i).hom.app X) := by
    have := (F.map (𝟙 i).toLoc).additive
    have := (F.map (𝟙 i).toLoc).linear
    have := (F.map (𝟙 i).toLoc).preservesColimits
    have := (σ i).additive
    have := (σ i).linear
    have := (σ i).preservesColimits
    refine congr_app (natTrans_ext_of_restriction k (inducedFunctor (obj i))
      (A := push F (𝟙 i) ⋙ (σ i).functor) (A' := (σ i).functor) (α := (ν (𝟙 i)).hom)
      (β := Functor.whiskerRight (pushId F i).hom (σ i).functor) fun b => ?_) X
    have h := hν (𝟙 i) b b ((pushId F i).hom.app (obj i b))
    rw [totalArrow_pushId] at h
    refine (cancel_mono ((ι i).app b).hom).1 ?_
    exact (congrArg (_ ≫ ·) ((congrArg ((ι i).hom.app b ≫ ·)
      ((congrArg y.map ((cocartesian obj).Q.map_id _)).trans (y.map_id _))).trans
        (Category.comp_id _)).symm).trans h
  have hcomp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (X : (F.obj ⟨i⟩).carrier) :
      (ν (f ≫ g)).hom.app X = (σ l).functor.map ((pushComp F f g).hom.app X) ≫
        (ν g).hom.app ((push F f).obj X) ≫ (ν f).hom.app X := by
    have := (F.map (f ≫ g).toLoc).additive
    have := (F.map (f ≫ g).toLoc).linear
    have := (F.map (f ≫ g).toLoc).preservesColimits
    have := (σ l).additive
    have := (σ l).linear
    have := (σ l).preservesColimits
    have := (σ i).additive
    have := (σ i).linear
    refine congr_app (natTrans_ext_of_restriction k (inducedFunctor (obj i))
      (A := push F (f ≫ g) ⋙ (σ l).functor) (A' := (σ i).functor) (α := (ν (f ≫ g)).hom)
      (β := Functor.whiskerRight (pushComp F f g).hom (σ l).functor ≫
        Functor.whiskerLeft (push F f) (ν g).hom ≫ (ν f).hom) fun b => ?_) X
    obtain ⟨c, ⟨a⟩⟩ := hpush f b
    obtain ⟨d, ⟨a'⟩⟩ := hpush g c
    let Y : Total obj ⥤ P := (cocartesian obj).Q ⋙ y
    have ha : IsIso (Y.map (totalArrow obj f a.hom)) :=
      @Functor.map_isIso _ _ _ _ _ _ y _ (isIso_Q_totalArrow obj f a)
    have ha' : IsIso (Y.map (totalArrow obj g a'.hom)) :=
      @Functor.map_isIso _ _ _ _ _ _ y _ (isIso_Q_totalArrow obj g a')
    refine (cancel_mono ((ι i).app b).hom).1 ?_
    refine (cancel_mono (Y.map (totalArrow obj f a.hom))).1 ?_
    refine (cancel_mono (Y.map (totalArrow obj g a'.hom))).1 ?_
    have h := hν (f ≫ g) b d
      ((pushComp F f g).hom.app (obj i b) ≫ (push F g).map a.hom ≫ a'.hom)
    have h₁ := hν f b c a.hom
    have h₂ := hν g c d a'.hom
    have h₃ := (ν g).hom.naturality a.hom
    rw [← totalArrow_comp] at h
    exact natIso_comp_square (σ l).functor Y h h₁ h₂ h₃
  refine ⟨D, y, mkCocone σ ν hid hcomp,
    ⟨hyFull, hyFaith, hy, ⟨ι, fun {i j} f b c u => ?_⟩⟩⟩
  exact (congrArg (· ≫ _) (natIso_mkCocone σ ν hid hcomp f (obj i b))).trans (hν f b c u)

/-- Every small diagram of presentable linear categories has a bicolimit. -/
theorem exists_isBicolimit :
    ∃ (D : PresentableLinearCategory.{w, w, w + 1} k)
      (σ : F ⟶ constPseudofunctor (LocallyDiscrete J) D), Canon.IsBicolimit σ := by
  obtain ⟨B, obj, hFull, hFaith, hpush⟩ := exists_generators F
  obtain ⟨D, y, σ, h⟩ := exists_isPresented obj fun f b => hpush f b
  exact ⟨D, σ, h.isBicolimit fun f b => hpush f b⟩

end FactorizationHomology.Bridge

end

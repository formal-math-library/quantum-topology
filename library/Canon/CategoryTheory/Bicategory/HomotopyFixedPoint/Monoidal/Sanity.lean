import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.Monoidal

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.HomotopyFixedPointMonoidalSanity

/-- Components of heterogeneously equal transformations between equal homomorphisms are
heterogeneously equal. -/
theorem app_heq {C : Type u} [Bicategory.{w, v} C] {P Q P' Q' : C ⥤ᵖ C} (x : P ⟶ Q)
    (y : P' ⟶ Q') (hP : P = P') (hQ : Q = Q') (h : HEq x y) (c : C) :
    HEq (x.app c) (y.app c) := by
  subst hP hQ; obtain rfl := eq_of_heq h; rfl

/-- Heterogeneously equal paths with equal endpoints agree pointwise. -/
theorem path_apply_of_heq {X : Type u₁} [TopologicalSpace X] {a b a' b' : X} {p : Path a b}
    {q : Path a' b'} (ha : a = a') (hb : b = b') (h : HEq p q) (t : unitInterval) :
    p t = q t := by
  subst ha hb; obtain rfl := eq_of_heq h; rfl

section AutEquiv

variable {C : Type u} [Bicategory.{w, v} C] (S : AutEquiv.CompositionMonoidal C)

/-- `F ⊗ F'` is the composite `F ∘ F'`: it applies `F'` first, `(F ⊗ F')(c) = F(F'(c))`.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
theorem tensorObj_obj (F F' : AutEquiv C) (c : C) :
    (S.tensor.obj (F, F')).toPseudofunctor.obj c =
      F.toPseudofunctor.obj (F'.toPseudofunctor.obj c) :=
  (congrArg (fun P : C ⥤ᵖ C => P.obj c) (S.tensorObj_eq F F')).trans rfl

/-- The tensor of 1-cells is horizontal composition: `(σ ⊗ τ)_c = F(τ_c) ≫ σ_{G'(c)}`.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
theorem tensorHom_app {F G F' G' : AutEquiv C} (σ : F ⟶ G) (τ : F' ⟶ G') (c : C) :
    HEq ((AutEquiv.trans (S.tensor.map (σ ×ₘ τ))).app c)
      (F.toPseudofunctor.map ((AutEquiv.trans τ).app c) ≫
        (AutEquiv.trans σ).app (G'.toPseudofunctor.obj c)) :=
  app_heq _ _ (S.tensorObj_eq F F') (S.tensorObj_eq G G') (S.tensorHom_eq σ τ) c

/-- The unit `I` is neutral on objects: `(I ⊗ F)(c) = F(c)`.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
theorem unit_tensorObj_obj (F : AutEquiv C) (c : C) :
    (S.tensor.obj (S.tensorUnit.unit, F)).toPseudofunctor.obj c = F.toPseudofunctor.obj c := by
  have h := S.tensorObj_eq S.tensorUnit.unit F
  rw [S.unit_eq] at h
  exact (congrArg (fun P : C ⥤ᵖ C => P.obj c) h).trans rfl

end AutEquiv

section FundamentalTwoGroupoid

variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FundamentalTwoGroupoid.Coherent G] (S : FundamentalTwoGroupoid.PointwiseMonoidal G)

/-- The tensor of paths is the pointwise product: `(γ ⊗ δ)(t) = γ(t) · δ(t)`.
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem tensorHom_apply {x x' y y' : FundamentalTwoGroupoid G} (γ : x ⟶ x') (δ : y ⟶ y')
    (t : unitInterval) : (S.tensor.map (γ ×ₘ δ)).as t = γ.as t * δ.as t := by
  rw [path_apply_of_heq (S.tensorObj_as x y) (S.tensorObj_as x' y') (S.tensorHom_as γ δ) t,
    Path.mul_apply]

/-- The unit object is `1` and is neutral: `1 ⊗ x = x`.
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem unit_tensorObj (x : FundamentalTwoGroupoid G) :
    (S.tensor.obj (S.tensorUnit.unit, x)).as = x.as := by
  rw [S.tensorObj_as, S.unit_as, one_mul]

/-- The left unitor `1 ⊗ x ⟶ x` is the constant path at `x`.
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem lApp_apply (x : FundamentalTwoGroupoid G) (t : unitInterval) :
    (S.tensorUnit.lApp x).as t = x.as :=
  path_apply_of_heq (unit_tensorObj S x) rfl (S.lApp_as x) t

/-- The pentagon commutes on the nose: its two boundary composites
`((wx)y)z ⟶ w(x(yz))` are the same path.
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem pentagon_sides_eq (w x y z : FundamentalTwoGroupoid G) :
    S.tensorHom (S.assocApp w x y) (𝟙 z) ≫ S.assocApp w (S.tensorObj x y) z ≫
        S.tensorHom (𝟙 w) (S.assocApp x y z) =
      S.assocApp (S.tensorObj w x) y z ≫ S.assocApp w x (S.tensorObj y z) :=
  (S.pentagonator_eq w x y z).choose

/-- The pentagonator is trivial: followed by the transport back along `pentagon_sides_eq`, its
component is the identity 2-track (so no class of `π₂(G)` twists it).
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem pentagonator_hom_comp_eqToHom (w x y z : FundamentalTwoGroupoid G) :
    (S.pentagonator.app w x y z).hom ≫ eqToHom (pentagon_sides_eq S w x y z).symm = 𝟙 _ := by
  rw [(S.pentagonator_eq w x y z).choose_spec, eqToHom_trans, eqToHom_refl]

end FundamentalTwoGroupoid

/-- In the nonabelian group `S₃` (any group topology), the tensor of the objects `(0 1)` and
`(1 2)` of `Π₂(S₃)` is the product `(0 1)(1 2)`, which differs from `(1 2)(0 1)`.
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem tensorObj_perm [TopologicalSpace (Equiv.Perm (Fin 3))]
    [IsTopologicalGroup (Equiv.Perm (Fin 3))] [FundamentalTwoGroupoid.Coherent (Equiv.Perm (Fin 3))]
    (S : FundamentalTwoGroupoid.PointwiseMonoidal (Equiv.Perm (Fin 3))) :
    (S.tensor.obj (⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩)).as = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (S.tensor.obj (⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩)).as ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  rw [S.tensorObj_as]
  exact ⟨rfl, by decide⟩

end CategoryTheory.Bicategory.HomotopyFixedPointMonoidalSanity

noncomputable section

namespace CategoryTheory.Bicategory.HomotopyFixedPointMonoidalSanity.PrepWitness

section Discrete

open FundamentalTwoGroupoid

variable {X : Type u} [TopologicalSpace X] [DiscreteTopology X]

instance pathSubsingleton (a b : X) : Subsingleton (Path a b) :=
  ⟨fun p q => Path.ext (funext fun t => by
    rw [PreconnectedSpace.constant inferInstance p.continuous (x := t) (y := 0),
      PreconnectedSpace.constant inferInstance q.continuous (x := t) (y := 0), p.source,
      q.source])⟩

instance pathPathSubsingleton {a b : X} (p q : Path a b) : Subsingleton (Path p q) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- 2-tracks of a discrete space are unique. -/
theorem track_subsingleton {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) :
    Subsingleton (γ ⟶ δ) :=
  inferInstanceAs (Subsingleton (Quot _))

/-- The fundamental 2-groupoid of a discrete space satisfies the coherence laws. -/
instance coherent : Coherent X where
  id_whiskerLeft := by intros; exact (track_subsingleton _ _).elim _ _
  comp_whiskerLeft := by intros; exact (track_subsingleton _ _).elim _ _
  whiskerRight_id := by intros; exact (track_subsingleton _ _).elim _ _
  whiskerRight_comp := by intros; exact (track_subsingleton _ _).elim _ _
  whisker_assoc := by intros; exact (track_subsingleton _ _).elim _ _
  whisker_exchange := by intros; exact (track_subsingleton _ _).elim _ _
  pentagon := by intros; exact (track_subsingleton _ _).elim _ _
  triangle := by intros; exact (track_subsingleton _ _).elim _ _

instance twoCellSubsingleton {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) :
    Subsingleton (γ ⟶ δ) :=
  track_subsingleton γ δ

/-- Parallel 1-cells of `Π₂(X)` are equal for discrete `X`. -/
theorem oneCell_eq {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) : γ = δ := by
  obtain ⟨γ⟩ := γ; obtain ⟨δ⟩ := δ
  exact congrArg FundamentalGroupoid.mk (Subsingleton.elim γ δ)

/-- A path in a discrete space is constant. -/
theorem path_apply_of_discrete {a b : X} (p : Path a b) (s : unitInterval) : p s = a := by
  rw [PreconnectedSpace.constant inferInstance p.continuous (x := s) (y := 0), p.source]

/-- Two paths with the same ends in a discrete space are homotopic through constant paths. -/
theorem homotopy_of_discrete {a b : X} (p q : Path a b) :
    ∃ H : Path.Homotopy p q, ∀ t s : unitInterval, H (t, s) = a := by
  obtain rfl : p = q := Subsingleton.elim p q
  exact ⟨Path.Homotopy.refl p, fun _ s => path_apply_of_discrete p s⟩

omit [DiscreteTopology X] in
/-- Paths with equal endpoints and equal values are heterogeneously equal. -/
theorem path_heq {a b a' b' : X} (p : Path a b) (q : Path a' b') (ha : a = a') (hb : b = b')
    (h : ∀ t, p t = q t) : HEq p q := by
  subst ha hb; exact heq_of_eq (Path.ext (funext h))

/-- The unique 2-isomorphism between parallel 1-cells of `Π₂(X)`, `X` discrete. -/
def twoCell {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) : γ ≅ δ :=
  eqToIso (oneCell_eq γ δ)

/-- The constant path at `a`, read as a path `a ⟶ b` along `a = b`. -/
def constPath {a b : X} (h : a = b) : Path a b := (Path.refl a).cast rfl h.symm

/-- A strong transformation between homomorphisms into `Π₂(X)` agreeing on objects, with
constant paths as components. -/
def constTrans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ FundamentalTwoGroupoid X}
    (h : ∀ a, (F.obj a).as = (G.obj a).as) : F ⟶ G where
  app a := ⟨constPath (h a)⟩
  naturality _ := twoCell _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- An equivalence of homomorphisms into `Π₂(X)` agreeing on objects. -/
def constEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ FundamentalTwoGroupoid X)
    (h : ∀ a, (F.obj a).as = (G.obj a).as) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := constTrans h)
    (g := constTrans fun a => (h a).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => twoCell _ _) fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => twoCell _ _) fun _ => Subsingleton.elim _ _)

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

/-- The tensor homomorphism of `Π₂(G)`: group product, pointwise product of paths and of 2-tracks,
tensorator `mulTransTrack`, unit comparison `mulReflTrack`. -/
def pointwiseTensor : FundamentalTwoGroupoid G × FundamentalTwoGroupoid G ⥤ᵖ
    FundamentalTwoGroupoid G where
  obj x := ⟨x.1.as * x.2.as⟩
  map f := ⟨f.1.as.mul f.2.as⟩
  map₂ {_ _ f g} η :=
    mulTrackRight (γ := f.1.as) (γ₂ := g.1.as) η.1 f.2.as ≫
      mulTrackLeft g.1.as (γ' := f.2.as) (γ'₂ := g.2.as) η.2
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId x := ⟨mulReflTrack x.1.as x.2.as, (twoCell _ _).hom, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  mapComp f g := ⟨mulTransTrack f.1.as g.1.as f.2.as g.2.as, (twoCell _ _).hom,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- Tensor and the constant associator `(xy)z ⟶ x(yz)` of `Π₂(G)`. -/
def pointwiseS : TensorAssociator (FundamentalTwoGroupoid G) :=
  ⟨pointwiseTensor G, constEquiv _ _ fun x => mul_assoc x.1.1.as x.1.2.as x.2.as⟩

/-- Unit `1` and the constant unitors `1·x ⟶ x`, `x·1 ⟶ x` of `Π₂(G)`. -/
def pointwiseU : TensorUnit (pointwiseS G) :=
  ⟨⟨1⟩, constEquiv _ _ fun x => one_mul x.as, constEquiv _ _ fun x => mul_one x.as⟩

/-- The monoidal bicategory `Π₂(G)` of a discrete group `G` (HSV Definition 3.5): pentagonator
and 2-unitors are the unique 2-tracks, and every law holds as 2-tracks are unique. -/
def pointwiseM : MonoidalBicategory (FundamentalTwoGroupoid G) where
  toTensorAssociator := pointwiseS G
  pentagonator := ⟨fun _ _ _ _ => twoCell _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  tensorUnit := pointwiseU G
  twoUnitors := ⟨fun _ _ => twoCell _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => twoCell _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => twoCell _ _, fun _ _ => Subsingleton.elim _ _⟩
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

/-- The pointwise monoidal structure on `Π₂(G)` for a discrete group `G`.
Catalogue: qt-def-fundamental-2-groupoid. -/
def pointwiseMonoidalOfDiscrete : PointwiseMonoidal G where
  toMonoidalBicategory := pointwiseM G
  tensorObj_as _ _ := rfl
  tensorHom_as _ _ := HEq.rfl
  tensor_map₂ _ _ := HEq.rfl
  mapComp_eq _ _ _ _ := HEq.rfl
  mapId_eq _ _ := HEq.rfl
  unit_as := rfl
  assocApp_as x y z := path_heq _ _ rfl (mul_assoc x.as y.as z.as).symm fun _ => rfl
  lApp_as x := path_heq _ _ (one_mul x.as) rfl fun _ => one_mul x.as
  rApp_as x := path_heq _ _ (mul_one x.as) rfl fun _ => mul_one x.as
  assocNat_eq γ δ ε := by
    obtain ⟨H, hH⟩ := homotopy_of_discrete (X := G) _ _
    refine ⟨H, fun t s u _ => ?_, Subsingleton.elim _ _⟩
    rw [hH, path_apply_of_discrete γ.as, path_apply_of_discrete δ.as,
      path_apply_of_discrete ε.as]
    exact mul_assoc _ _ _
  lNat_eq γ := by
    obtain ⟨H, hH⟩ := homotopy_of_discrete (X := G) _ _
    refine ⟨H, fun t s u _ => ?_, Subsingleton.elim _ _⟩
    rw [hH, path_apply_of_discrete γ.as]
    exact one_mul _
  rNat_eq γ := by
    obtain ⟨H, hH⟩ := homotopy_of_discrete (X := G) _ _
    refine ⟨H, fun t s u _ => ?_, Subsingleton.elim _ _⟩
    rw [hH, path_apply_of_discrete γ.as]
    exact mul_one _
  pentagonator_eq _ _ _ _ := ⟨oneCell_eq _ _, Subsingleton.elim _ _⟩
  leftApp_eq _ _ := ⟨oneCell_eq _ _, Subsingleton.elim _ _⟩
  middleApp_eq _ _ := ⟨oneCell_eq _ _, Subsingleton.elim _ _⟩
  rightApp_eq _ _ := ⟨oneCell_eq _ _, Subsingleton.elim _ _⟩

end Discrete

section Aut

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Subsingleton (a ⟶ b)]
  [∀ (a b : C) (f g : a ⟶ b), Subsingleton (f ⟶ g)]

/-- The unique 2-isomorphism between (equal) parallel 1-cells of `C`. -/
def cellIso {a b : C} (f g : a ⟶ b) : f ≅ g := eqToIso (Subsingleton.elim f g)

instance modSubsingleton {P Q : C ⥤ᵖ C} (σ σ' : P ⟶ Q) : Subsingleton (σ ⟶ σ') :=
  ⟨fun _ _ => Pseudofunctor.StrongTrans.homCategory.ext fun _ => Subsingleton.elim _ _⟩

/-- Parallel transformations between endo-homomorphisms of `C` are equal. -/
theorem strongTrans_eq {P Q : C ⥤ᵖ C} (σ σ' : P ⟶ Q) : σ = σ' := by
  obtain ⟨app, nat, _, _, _⟩ := σ
  obtain ⟨app', nat', _, _, _⟩ := σ'
  obtain rfl : app = app' := funext fun _ => Subsingleton.elim _ _
  obtain rfl : @nat = @nat' := by
    funext a b f; exact Iso.ext (Subsingleton.elim _ _)
  rfl

/-- Endo-homomorphisms of `C` with the same action on objects are equal. -/
theorem pseudofunctor_eq {P Q : C ⥤ᵖ C} (h : ∀ c, P.obj c = Q.obj c) : P = Q := by
  rcases P with ⟨⟨⟨⟨Po, Pm⟩, Pm₂⟩, _, _⟩, Pi, Pc⟩
  rcases Q with ⟨⟨⟨⟨Qo, Qm⟩, Qm₂⟩, _, _⟩, Qi, Qc⟩
  obtain rfl : Po = Qo := funext h
  obtain rfl : @Pm = @Qm := by funext a b f; exact Subsingleton.elim _ _
  obtain rfl : @Pm₂ = @Qm₂ := by funext a b f g η; exact Subsingleton.elim _ _
  obtain rfl : @Pi = @Qi := by funext a; exact Iso.ext (Subsingleton.elim _ _)
  obtain rfl : @Pc = @Qc := by funext a b c f g; exact Iso.ext (Subsingleton.elim _ _)
  rfl

/-- Transformations between equal homomorphisms are heterogeneously equal. -/
theorem strongTrans_heq {P Q P' Q' : C ⥤ᵖ C} (hP : P = P') (hQ : Q = Q') (σ : P ⟶ Q)
    (σ' : P' ⟶ Q') : HEq σ σ' := by
  subst hP hQ; exact heq_of_eq (strongTrans_eq σ σ')

/-- A transformation from components (its naturality cells are the unique ones). -/
def transOf {P Q : C ⥤ᵖ C} (app : ∀ c, P.obj c ⟶ Q.obj c) : P ⟶ Q where
  app := app
  naturality _ := cellIso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- A transformation with a transformation back is a pseudo-natural equivalence. -/
theorem mem_of_pair {P Q : C ⥤ᵖ C} (σ : P ⟶ Q) (τ : Q ⟶ P) :
    (equivalenceClass (C ⥤ᵖ C)).mem σ :=
  ⟨τ, ⟨Pseudofunctor.StrongTrans.isoMk (fun _ => cellIso _ _) fun _ => Subsingleton.elim _ _⟩,
    ⟨Pseudofunctor.StrongTrans.isoMk (fun _ => cellIso _ _) fun _ => Subsingleton.elim _ _⟩⟩

/-- Homomorphisms with components both ways are equivalent in `C ⥤ᵖ C`. -/
theorem equivalent_of_app {P Q : C ⥤ᵖ C} (f : ∀ c, P.obj c ⟶ Q.obj c)
    (g : ∀ c, Q.obj c ⟶ P.obj c) : Bicategory.Equivalent (C ⥤ᵖ C) P Q :=
  ⟨transOf f, mem_of_pair _ (transOf g)⟩

/-- The identity homomorphism is an equivalence. -/
theorem isEquivalence_id : (Pseudofunctor.id C).IsEquivalence :=
  ⟨Pseudofunctor.id C, equivalent_of_app (fun c => 𝟙 c) (fun c => 𝟙 c),
    equivalent_of_app (fun c => 𝟙 c) (fun c => 𝟙 c)⟩

/-- A composite of equivalences is an equivalence. -/
theorem isEquivalence_comp {P Q : C ⥤ᵖ C} (hP : P.IsEquivalence) (hQ : Q.IsEquivalence) :
    (P.comp Q).IsEquivalence := by
  obtain ⟨P', ⟨e₁, f₁, -⟩, ⟨e₂, f₂, -⟩⟩ := hP
  obtain ⟨Q', ⟨e₃, f₃, -⟩, ⟨e₄, f₄, -⟩⟩ := hQ
  exact ⟨Q'.comp P',
    equivalent_of_app (fun c => e₃.app c ≫ Q.map (e₁.app (Q'.obj c)))
      (fun c => Q.map (f₁.app (Q'.obj c)) ≫ f₃.app c),
    equivalent_of_app (fun c => e₂.app c ≫ P'.map (e₄.app (P.obj c)))
      (fun c => P'.map (f₄.app (P.obj c)) ≫ f₂.app c)⟩

/-- The horizontal composite of pseudo-natural equivalences is one. -/
theorem mem_hcomp {F F' G G' : C ⥤ᵖ C} {σ : F ⟶ F'} {τ : G ⟶ G'}
    (hσ : (equivalenceClass (C ⥤ᵖ C)).mem σ) (hτ : (equivalenceClass (C ⥤ᵖ C)).mem τ) :
    (equivalenceClass (C ⥤ᵖ C)).mem (Pseudofunctor.StrongTrans.hcomp σ τ) := by
  obtain ⟨σ', -⟩ := hσ
  obtain ⟨τ', -⟩ := hτ
  exact mem_of_pair _ (Pseudofunctor.StrongTrans.hcomp σ' τ')

omit [∀ a b : C, Subsingleton (a ⟶ b)] [∀ (a b : C) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The auto-equivalence property of an object of `Aut(C)`. -/
theorem autProp (F : AutEquiv C) : F.toPseudofunctor.IsEquivalence :=
  Subtype.property (p := fun F : C ⥤ᵖ C => F.IsEquivalence) F

omit [∀ a b : C, Subsingleton (a ⟶ b)] [∀ (a b : C) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The pseudo-natural equivalence property of a 1-cell of `Aut(C)`. -/
theorem autMem {F G : AutEquiv C} (σ : F ⟶ G) :
    (equivalenceClass (C ⥤ᵖ C)).mem (AutEquiv.trans σ) :=
  σ.hom.of.2

/-- The object of `Aut(C)` given by an auto-equivalence. -/
def autObj (P : C ⥤ᵖ C) (h : P.IsEquivalence) : AutEquiv C :=
  (⟨P, h⟩ : {F : C ⥤ᵖ C // F.IsEquivalence})

/-- A 1-cell of `Aut(C)` from a pseudo-natural equivalence. -/
def autHom {F G : AutEquiv C} (σ : F.toPseudofunctor ⟶ G.toPseudofunctor)
    (h : (equivalenceClass (C ⥤ᵖ C)).mem σ) : F ⟶ G :=
  InducedBicategory.mkHom ⟨⟨σ, h⟩⟩

/-- A 2-cell of `Aut(C)` with prescribed components. -/
def autCellOf {F G : AutEquiv C} {σ σ' : F ⟶ G}
    (app : ∀ c, (AutEquiv.trans σ).app c ⟶ (AutEquiv.trans σ').app c) : σ ⟶ σ' :=
  ⟨⟨PredicateSubbicategory.isoMk (Pseudofunctor.StrongTrans.isoMk
    (fun c => ⟨app c, eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩) fun _ => Subsingleton.elim _ _)⟩⟩

instance autCellSubsingleton {F G : AutEquiv C} (σ σ' : F ⟶ G) : Subsingleton (σ ⟶ σ') :=
  ⟨fun x y => by
    obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    obtain rfl : x = y :=
      Iso.ext ((modSubsingleton (AutEquiv.trans σ) (AutEquiv.trans σ')).elim _ _)
    rfl⟩

/-- The unique 2-isomorphism between parallel 1-cells of `Aut(C)`. -/
def autIso {F G : AutEquiv C} (σ σ' : F ⟶ G) : σ ≅ σ' :=
  ⟨autCellOf fun _ => eqToHom (Subsingleton.elim _ _),
    autCellOf fun _ => eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- A transformation into `Aut(C)` from components. -/
def autTrans {B : Type*} [Bicategory B] {P Q : B ⥤ᵖ AutEquiv C}
    (app : ∀ b, P.obj b ⟶ Q.obj b) : P ⟶ Q where
  app := app
  naturality _ := autIso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- An equivalence of homomorphisms into `Aut(C)` from components both ways. -/
def autEquivOf {B : Type*} [Bicategory B] (P Q : B ⥤ᵖ AutEquiv C)
    (f : ∀ b, P.obj b ⟶ Q.obj b) (g : ∀ b, Q.obj b ⟶ P.obj b) : Bicategory.Equivalence P Q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := autTrans f) (g := autTrans g)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => autIso _ _) fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => autIso _ _) fun _ => Subsingleton.elim _ _)

/-- The 1-cell of `Aut(C)` between auto-equivalences agreeing on objects whose components are
identities (transports along `rfl`-type equalities). -/
def autObjHom {F G : AutEquiv C} (h : ∀ c, F.toPseudofunctor.obj c = G.toPseudofunctor.obj c) :
    F ⟶ G :=
  autHom (transOf fun c => eqToHom (h c)) (mem_of_pair _ (transOf fun c => eqToHom (h c).symm))

variable (C) in
/-- The tensor of `Aut(C)`: composition `F ⊗ F' = F ∘ F'`, horizontal composition `hcomp τ σ` of
pseudo-natural equivalences and of modifications (components `F(Δ_c) ▷ σ ≫ F(τ'_c) ◁ Γ`). -/
def autTensor : AutEquiv C × AutEquiv C ⥤ᵖ AutEquiv C where
  obj X := autObj (X.2.toPseudofunctor.comp X.1.toPseudofunctor)
    (isEquivalence_comp (autProp X.2) (autProp X.1))
  map f := autHom (Pseudofunctor.StrongTrans.hcomp (AutEquiv.trans f.2) (AutEquiv.trans f.1))
    (mem_hcomp (autMem f.2) (autMem f.1))
  map₂ {X Y f g} η := autCellOf fun c =>
    X.1.toPseudofunctor.map₂ (AutEquiv.app η.2 c) ▷
        (AutEquiv.trans f.1).app (Y.2.toPseudofunctor.obj c) ≫
      X.1.toPseudofunctor.map ((AutEquiv.trans g.2).app c) ◁
        AutEquiv.app η.1 (Y.2.toPseudofunctor.obj c)
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId _ := autIso _ _
  mapComp _ _ := autIso _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

variable (C) in
/-- Tensor and identity associator `F ∘ (F' ∘ F'') ⟶ (F ∘ F') ∘ F''` of `Aut(C)`. -/
def autS : TensorAssociator (AutEquiv C) :=
  ⟨autTensor C, autEquivOf _ _ (fun _ => autObjHom fun _ => rfl)
    (fun _ => autObjHom fun _ => rfl)⟩

variable (C) in
/-- Unit `id_C` and identity unitors of `Aut(C)`. -/
def autU : TensorUnit (autS C) :=
  ⟨autObj (Pseudofunctor.id C) isEquivalence_id,
    autEquivOf _ _ (fun _ => autObjHom fun _ => rfl) (fun _ => autObjHom fun _ => rfl),
    autEquivOf _ _ (fun _ => autObjHom fun _ => rfl) (fun _ => autObjHom fun _ => rfl)⟩

variable (C) in
/-- The monoidal bicategory `Aut(C)` (composition as tensor) for a bicategory `C` whose 1-cells
and 2-cells are unique; pentagonator and 2-unitors are the unique invertible modifications. -/
def autM : MonoidalBicategory (AutEquiv C) where
  toTensorAssociator := autS C
  pentagonator := ⟨fun _ _ _ _ => autIso _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  tensorUnit := autU C
  twoUnitors := ⟨fun _ _ => autIso _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => autIso _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => autIso _ _, fun _ _ => Subsingleton.elim _ _⟩
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

variable (C) in
/-- The composition monoidal structure of Remark 3.7 on `Aut(C)`, `C` with unique cells.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
def compositionMonoidalOfThin : AutEquiv.CompositionMonoidal C where
  toMonoidalBicategory := autM C
  tensorObj_eq _ _ := rfl
  tensorHom_eq _ _ := HEq.rfl
  tensor_map₂_app _ _ _ := HEq.rfl
  unit_eq := rfl
  assocApp_eq _ _ _ := by
    refine strongTrans_heq ?_ ?_ _ _ <;> exact pseudofunctor_eq fun _ => rfl
  lApp_eq _ := by
    refine strongTrans_heq ?_ ?_ _ _ <;> exact pseudofunctor_eq fun _ => rfl
  rApp_eq _ := by
    refine strongTrans_heq ?_ ?_ _ _ <;> exact pseudofunctor_eq fun _ => rfl
  tensor_mapComp_app _ _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  tensor_mapId_app _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  assocNat_app _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  lNat_app _ _ := heq_of_eq (Subsingleton.elim _ _)
  rNat_app _ _ := heq_of_eq (Subsingleton.elim _ _)
  pentagonator_app _ _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  leftApp_app _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  middleApp_app _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  rightApp_app _ _ _ := heq_of_eq (Subsingleton.elim _ _)

end Aut

/-- 1-cells of the locally discrete bicategory on a discrete category are unique. -/
instance discreteOneCellSubsingleton {α : Type} (a b : LocallyDiscrete (Discrete α)) :
    Subsingleton (a ⟶ b) :=
  ⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩

/-- The auto-equivalence of the discrete bicategory on `Fin 3` swapping the objects `0` and `1`. -/
def swapPf : LocallyDiscrete (Discrete (Fin 3)) ⥤ᵖ LocallyDiscrete (Discrete (Fin 3)) :=
  (Discrete.functor fun i : Fin 3 => (⟨Equiv.swap 0 1 i⟩ : Discrete (Fin 3))).toPseudofunctor

/-- `swap ∘ swap` fixes every object. -/
theorem swapPf_swapPf (c : LocallyDiscrete (Discrete (Fin 3))) :
    c = swapPf.obj (swapPf.obj c) := by
  obtain ⟨⟨i⟩⟩ := c
  change _ = (⟨⟨Equiv.swap 0 1 (Equiv.swap 0 1 i)⟩⟩ : LocallyDiscrete (Discrete (Fin 3)))
  rw [Equiv.swap_apply_self]

/-- The swap is an auto-equivalence (its own inverse). -/
theorem swapPf_isEquivalence : swapPf.IsEquivalence :=
  ⟨swapPf, equivalent_of_app (fun c => eqToHom (swapPf_swapPf c))
      (fun c => eqToHom (swapPf_swapPf c).symm),
    equivalent_of_app (fun c => eqToHom (swapPf_swapPf c))
      (fun c => eqToHom (swapPf_swapPf c).symm)⟩

/-- The discrete topology on the symmetric group `S₃` (used as a local instance only). -/
@[instance_reducible]
def perm3Topology : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `perm3Topology` is discrete. -/
theorem perm3_discreteTopology : @DiscreteTopology (Equiv.Perm (Fin 3)) perm3Topology :=
  @DiscreteTopology.mk _ perm3Topology rfl

end CategoryTheory.Bicategory.HomotopyFixedPointMonoidalSanity.PrepWitness

namespace HFPMSanity

open CategoryTheory.Bicategory.HomotopyFixedPointMonoidalSanity.PrepWitness

attribute [local instance] perm3Topology perm3_discreteTopology

/-- `Aut(C)` for `C` the discrete bicategory on the three-element set `Fin 3` (objects `0, 1, 2`,
identity 1- and 2-cells only): its objects are the auto-equivalences of `C`, which act on the
three objects by permutations, with the composition monoidal structure of Remark 3.7 (tensor
`F ⊗ F' = F ∘ F'`, unit `id_C`, identity associator and unitors).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.7.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
def compositionMonoidal_prepWitness :
    AutEquiv.CompositionMonoidal (LocallyDiscrete (Discrete (Fin 3))) :=
  compositionMonoidalOfThin _

/-- Nondegeneracy of `compositionMonoidal_prepWitness`: the swap is an object of `Aut(C)`
different from the unit `id_C` (it moves the object `0` to `1`).
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
theorem swap_ne_unit_prepWitness :
    (autObj swapPf swapPf_isEquivalence).toPseudofunctor ≠
      compositionMonoidal_prepWitness.tensorUnit.unit.toPseudofunctor := by
  intro h
  have h0 : (swapPf.obj ⟨⟨0⟩⟩).as.as = (Pseudofunctor.id _ |>.obj
      (⟨⟨0⟩⟩ : LocallyDiscrete (Discrete (Fin 3)))).as.as :=
    congrArg (fun P : LocallyDiscrete (Discrete (Fin 3)) ⥤ᵖ _ => (P.obj ⟨⟨0⟩⟩).as.as) h
  change Equiv.swap (0 : Fin 3) 1 0 = 0 at h0
  rw [Equiv.swap_apply_left] at h0
  exact absurd h0 (by decide)

/-- `Π₂(S₃)`, `S₃` discrete, with its pointwise monoidal structure: objects the six permutations
with tensor the (non-commutative) group product, unit the identity permutation.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
def pointwiseMonoidal_prepWitness :
    FundamentalTwoGroupoid.PointwiseMonoidal (Equiv.Perm (Fin 3)) :=
  pointwiseMonoidalOfDiscrete _

/-- Nondegeneracy of `pointwiseMonoidal_prepWitness`: the tensor of `(0 1)` and `(1 2)` depends
on the order.
Catalogue: qt-def-fundamental-2-groupoid. -/
theorem perm3_tensor_noncomm_prepWitness :
    (pointwiseMonoidal_prepWitness.tensor.obj (⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩)).as ≠
      (pointwiseMonoidal_prepWitness.tensor.obj (⟨Equiv.swap 1 2⟩, ⟨Equiv.swap 0 1⟩)).as := by
  change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1
  decide

end HFPMSanity

end


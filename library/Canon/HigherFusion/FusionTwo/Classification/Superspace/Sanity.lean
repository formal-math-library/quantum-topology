import Canon.HigherFusion.FusionTwo.Classification.BZTwo.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ClassifyingOrbits
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Induced
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Tests for maps of superspaces

* **Nerves.** `Bℤ/2` acting on itself by translation sends the trivial edge to the non-trivial one,
  and a trivial involution gives a trivial action.
* **Spaces of equivariant maps.** They are Kan complexes.  Maps of superspaces give vertices.
  There is no equivariant map from the point to the translation superspace, not even up to
  homotopy, while the universal space has one up to homotopy and none strictly.
* **Composition, restriction, homotopy.** They are functorial, commute with each other and act on
  maps by composition; exchanging two points exchanges the two components of the maps from the
  point, and restriction to one of the points finds it; equivariant functors related by a natural
  transformation into a groupoid are homotopic and two different components are not.
* **Restriction up to homotopy.** The identity of the universal space is the restriction of a map
  from the point; on path components restriction along a map is the only family that is natural in
  the target and takes the identity to that map.
* **Equivariance.** Homotopic maps of superspaces are homotopic as maps of simplicial sets, and two
  maps into `K(ℤ/2, 2)` show that the converse fails.
-/

namespace HigherFusion.SuperspaceSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open BZTwoSanity

theorem translation_smul :
    HigherCat.smulApp BZTwo.{u}.X translation.superspace.X (edge gen) (edge 1) = edge gen := by
  refine (edge_label _).symm.trans (congrArg edge ?_)
  exact (mul_one (M := Parity.{u}) _).trans translation_pow_gen

theorem trivialInvolution_smul {C : Type u} [Category.{u} C] {n : SimplexCategoryᵒᵖ}
    (z : BZTwo.{u}.X.obj n) (x : (trivialInvolution C).superspace.X.obj n) :
    HigherCat.smulApp BZTwo.X (trivialInvolution C).superspace.X z x = x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change x.map f ≫ (trivialInvolution C).pow _ _ = x.map f
  unfold IdInvolution.pow
  split <;> exact Category.comp_id _

/-- The nerve of a groupoid with an involution is a Kan complex. -/
instance kanComplex_superspace {C : Type u} [Groupoid.{u} C] (θ : IdInvolution C) :
    SSet.KanComplex θ.superspace.X :=
  HigherCat.kanComplex_nerve_of_groupoid C

instance : SSet.KanComplex translation.{u}.superspace.X :=
  HigherCat.kanComplex_nerve_of_groupoid ParityCat.{u}

instance {T : Type u} : SSet.KanComplex (trivialInvolution (Discrete T)).superspace.X :=
  HigherCat.kanComplex_nerve_of_groupoid (Discrete T)

/-- The point, a superspace with the trivial action. -/
noncomputable def point : Superspace.{u} :=
  (trivialInvolution (Discrete PUnit.{u + 1})).superspace

/-- The universal space with its free action. -/
noncomputable def universal : Superspace.{u} where
  X := HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X

instance : SSet.KanComplex universal.{u}.X :=
  CobordismGeneral.kanComplex_universalSpace BZTwo.{u}.X

/-- The space of equivariant maps into a Kan complex is a Kan complex, so that its path components
are homotopy classes. -/
theorem kanComplex_mapSpace (X Y : Superspace.{u}) [SSet.KanComplex Y.X] :
    SSet.KanComplex (Superspace.mapSpace X Y) :=
  letI := HigherCat.tensorModObj BZTwo.{u}.X
    (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X) X.X
  FusionFieldTheory.kanComplex_equivariantHom_of_free fun _ p _ _ h =>
    HigherCat.smulApp_universalSpace_injective BZTwo.X p.1 (congrArg Prod.fst h)

section Vertices

variable {X Y : Superspace.{u}} [SSet.KanComplex Y.X]

theorem toMapSpace_app (f : X ⟶ Y) (c : SimplexCategoryᵒᵖ) (b : op ⦋0⦌ ⟶ c)
    (p : HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X |>.obj c) (x : X.X.obj c) :
    (Superspace.toMapSpace f).1.app c b (p, x) = f.hom.app c x :=
  rfl

theorem mapSpacePost_vertex {Z : Superspace.{u}} [SSet.KanComplex Z.X] (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Superspace.mapSpacePost X g).app _ (Superspace.toMapSpace f) = Superspace.toMapSpace (f ≫ g) :=
  Subtype.ext rfl

theorem mapSpacePre_vertex {W : Superspace.{u}} (e : W ⟶ X) (f : X ⟶ Y) :
    (Superspace.mapSpacePre e Y).app _ (Superspace.toMapSpace f) = Superspace.toMapSpace (e ≫ f) :=
  Subtype.ext rfl

theorem mapSpacePost_id : Superspace.mapSpacePost X (𝟙 Y) = 𝟙 (Superspace.mapSpace X Y) :=
  rfl

theorem mapSpacePre_id : Superspace.mapSpacePre (𝟙 X) Y = 𝟙 (Superspace.mapSpace X Y) :=
  rfl

/-- Composition on the target commutes with restriction on the source, so a commuting square of
maps of superspaces gives one of spaces of maps. -/
theorem mapSpacePre_post_comm {W Z : Superspace.{u}} [SSet.KanComplex Z.X] (e : W ⟶ X)
    (g : Y ⟶ Z) :
    Superspace.mapSpacePre e Y ≫ Superspace.mapSpacePost W g =
      Superspace.mapSpacePost X g ≫ Superspace.mapSpacePre e Z :=
  rfl

theorem mapSpacePost_comp {Z Z' : Superspace.{u}} [SSet.KanComplex Z.X] [SSet.KanComplex Z'.X]
    (g : Y ⟶ Z) (h : Z ⟶ Z') :
    Superspace.mapSpacePost X (g ≫ h) =
      Superspace.mapSpacePost X g ≫ Superspace.mapSpacePost X h :=
  rfl

theorem mapSpacePre_comp {W W' : Superspace.{u}} (d : W' ⟶ W) (e : W ⟶ X) :
    Superspace.mapSpacePre (d ≫ e) Y =
      Superspace.mapSpacePre e Y ≫ Superspace.mapSpacePre d Y :=
  rfl

end Vertices

/-- The trivial edge of the point. -/
noncomputable abbrev pointEdge : point.{u}.X _⦋1⦌ :=
  ComposableArrows.mk₁ (𝟙 (Discrete.mk PUnit.unit))

/-- The point has one simplex in each dimension. -/
theorem point_subsingleton (n : SimplexCategoryᵒᵖ) (x y : point.{u}.X.obj n) : x = y :=
  CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := Discrete PUnit) _ _)
    fun _ _ _ => Subsingleton.elim _ _

theorem mapSpace_point_translation_isEmpty :
    IsEmpty ((Superspace.mapSpace point.{u} translation.superspace) _⦋0⦌) := by
  refine ⟨fun ⟨a, ha⟩ => ?_⟩
  -- the label of the value at the edge of the universal space with entries `p`, `q`
  let φ : Parity.{u} → Parity.{u} → Parity.{u} := fun p q =>
    label (a.app (op ⦋1⦌) (⦋1⦌.const ⦋0⦌ 0).op (![edge p, edge q], pointEdge))
  have hg : φ gen gen = gen * φ 1 1 := by
    let := HigherCat.tensorModObj BZTwo.{u}.X
      (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X) point.X
    have h := congrArg label (ha (op ⦋1⦌) (⦋1⦌.const ⦋0⦌ 0).op (edge gen)
      (![edge 1, edge 1], pointEdge))
    have q : HigherCat.smulApp BZTwo.X
        (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ point.X) (edge gen)
        (![edge 1, edge 1], pointEdge) = (![edge gen, edge gen], pointEdge) := by
      refine Prod.ext (funext fun i => ?_) (point_subsingleton _ _ _)
      fin_cases i <;> exact (edge_label _).symm.trans (congrArg edge (mul_one gen))
    rw [q] at h
    exact h.trans (congrArg (· * φ 1 1) translation_pow_gen)
  have hφ : ∀ p₀ q₀ p₁ q₁ p₂ q₂ : Parity.{u},
      φ (q₀ * p₀) (q₂ * p₂) = φ q₁ q₂ * φ p₀ p₁ := by
    intro p₀ q₀ p₁ q₁ p₂ q₂
    let s : Parity.{u} → Parity.{u} → BZTwo.{u}.X _⦋2⦌ := fun p q =>
      ComposableArrows.mk₂ (show SingleObj.star Parity.{u} ⟶ SingleObj.star Parity.{u} from p)
        (show SingleObj.star Parity.{u} ⟶ SingleObj.star Parity.{u} from q)
    let t : (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ point.X) _⦋2⦌ :=
      (![s p₀ q₀, s p₁ q₁, s p₂ q₂], point.X.map (⦋2⦌.const ⦋0⦌ 0).op
        (ComposableArrows.mk₀ (Discrete.mk PUnit.unit)))
    have face : ∀ (δ : ⦋1⦌ ⟶ ⦋2⦌),
        label (a.app (op ⦋1⦌) (⦋1⦌.const ⦋0⦌ 0).op
          ((HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ point.X).map δ.op t)) =
        label (translation.superspace.X.map δ.op (a.app (op ⦋2⦌) (⦋2⦌.const ⦋0⦌ 0).op t)) := by
      intro δ
      have h := congrArg (fun m => label (m t))
        (a.naturality δ.op (⦋2⦌.const ⦋0⦌ 0).op)
      exact h
    have e : ∀ (p q : Parity.{u}) (r : (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X
        ⊗ point.X) _⦋1⦌), label (r.1 0) = p → label (r.1 1) = q →
        label (a.app (op ⦋1⦌) (⦋1⦌.const ⦋0⦌ 0).op r) = φ p q := by
      rintro p q ⟨r, x⟩ h₀ h₁
      obtain rfl : x = pointEdge := point_subsingleton _ _ _
      have : r = ![edge p, edge q] := funext fun i => by
        fin_cases i
        · exact (edge_label _).symm.trans (congrArg edge h₀)
        · exact (edge_label _).symm.trans (congrArg edge h₁)
      rw [this]
    let U := HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ point.X
    have e₁ := e (q₀ * p₀) (q₂ * p₂) (U.map (SimplexCategory.δ 1).op t) rfl rfl
    have e₀ := e q₁ q₂ (U.map (SimplexCategory.δ 0).op t) rfl rfl
    have e₂ := e p₀ p₁ (U.map (SimplexCategory.δ 2).op t) rfl rfl
    rw [← e₁, ← e₀, ← e₂, face, face, face]
    exact Functor.map_comp (a.app (op ⦋2⦌) (⦋2⦌.const ⦋0⦌ 0).op t)
      (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  have h₀ : φ 1 1 = 1 := by
    have h := hφ 1 1 1 1 1 1
    simp only [mul_one] at h
    exact (mul_eq_left (a := φ 1 1) (b := φ 1 1)).1 h.symm
  have h₂ : φ 1 gen = 1 := by
    have h := hφ 1 1 gen 1 1 1
    simp only [mul_one] at h
    exact (mul_eq_left (a := φ 1 1) (b := φ 1 gen)).1 h.symm
  have h₁ : φ gen gen = φ 1 1 := by
    have h := hφ 1 gen 1 1 1 gen
    simp only [mul_one, h₀, h₂] at h
    exact h.trans h₀.symm
  exact gen_ne_one ((mul_eq_right (a := gen) (b := φ 1 1)).1 (hg.symm.trans h₁))

theorem mapSpace_point_universal_nonempty :
    Nonempty ((Superspace.mapSpace point.{u} universal) _⦋0⦌) :=
  letI := HigherCat.tensorModObj BZTwo.{u}.X
    (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X) point.X
  ⟨⟨Functor.HomObj.ofNatTrans (fst _ point.X), fun _ _ _ _ => rfl⟩⟩

theorem no_map_point_universal (f : point.{u} ⟶ universal) : False := by
  have h := (HigherCat.isModHom_iff_smulApp BZTwo.X point.X universal.X f.hom).1 inferInstance
    (op ⦋1⦌) (edge gen) pointEdge
  rw [point_subsingleton (op ⦋1⦌) (HigherCat.smulApp BZTwo.X point.X (edge gen) pointEdge)
    pointEdge] at h
  have h0 := congrArg label (congrFun h 0)
  change label (f.hom.app (op ⦋1⦌) pointEdge 0) =
    gen * label (f.hom.app (op ⦋1⦌) pointEdge 0) at h0
  exact gen_ne_one
    ((mul_eq_right (a := gen) (b := label (f.hom.app (op ⦋1⦌) pointEdge 0))).1 h0.symm)

/-- A string followed by a homotopy at a constant time is the string followed by an end. -/
theorem prod'_comp_of_forall_eq {C D : Type u} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D}
    (α : F ⟶ G) {N : ℕ} (p : Fin N ⥤ C) (t : Fin N →o Fin 2) (x : Fin 2) (ht : ∀ i, t i = x) :
    Functor.prod' p t.monotone.functor ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ α).flip =
      p ⋙ (ComposableArrows.mk₁ α).obj x := by
  obtain rfl : t = OrderHom.const _ x := OrderHom.ext _ _ (funext ht)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  have h : (OrderHom.const (Fin N) x).monotone.functor.map f = 𝟙 x := Subsingleton.elim _ _
  simp only [Functor.comp_map, Functor.prod'_map, h]
  change ((ComposableArrows.mk₁ α).obj x).map (p.map f) ≫
    ((ComposableArrows.mk₁ α).map (𝟙 x)).app (p.obj j) = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Functors related by a natural transformation give homotopic maps of superspaces with
trivial actions. -/
theorem homotopic_of_natTrans {C D : Type u} [Category.{u} C] [Groupoid.{u} D] {F G : C ⥤ D}
    (α : F ⟶ G) :
    Superspace.Homotopic
      (IdInvolution.superspaceMap (θ := trivialInvolution C) (η := trivialInvolution D) F
        fun _ => F.map_id _)
      (IdInvolution.superspaceMap (θ := trivialInvolution C) (η := trivialInvolution D) G
        fun _ => G.map_id _) := by
  let P := (trivialInvolution C).superspace.X
  let K := (trivialInvolution D).superspace.X
  let H : C × Fin 2 ⥤ D := Functor.uncurry.obj (ComposableArrows.mk₁ α).flip
  let a : ((ihom P).obj K) _⦋1⦌ :=
    { app := fun _ b => ↾fun p => Functor.prod' p b.unop.toOrderHom.monotone.functor ⋙ H
      naturality := fun _ _ => rfl }
  have ha : a ∈ (HigherCat.equivariantHom BZTwo.X P K).obj (op ⦋1⦌) := fun c b z p =>
    (congrArg (a.app c b) (trivialInvolution_smul z p)).trans (trivialInvolution_smul z _).symm
  have end₀ : ((ihom P).obj K).map (SimplexCategory.δ (1 : Fin 2)).op a =
      Functor.HomObj.ofNatTrans (nerveMap F) := by
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    refine prod'_comp_of_forall_eq α p ((SimplexCategory.δ (1 : Fin 2)).op ≫ b).unop.toOrderHom
      0 fun i => ?_
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (b.unop.toOrderHom i) = 0
    rw [Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom i) 0]
    rfl
  have end₁ : ((ihom P).obj K).map (SimplexCategory.δ (0 : Fin 2)).op a =
      Functor.HomObj.ofNatTrans (nerveMap G) := by
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    refine prod'_comp_of_forall_eq α p ((SimplexCategory.δ (0 : Fin 2)).op ≫ b).unop.toOrderHom
      1 fun i => ?_
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (b.unop.toOrderHom i) = 1
    rw [Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom i) 0]
    rfl
  let a' : (Superspace.mapSpace (trivialInvolution C).superspace
      (trivialInvolution D).superspace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => a.app c b p.2
       naturality := fun φ b => by
         ext p
         exact congrArg (fun m => m p.2) (a.naturality φ b) },
      fun c b z p => ha c b z p.2⟩
  refine SSet.π₀.sound { edge := a', src_eq := Subtype.ext ?_, tgt_eq := Subtype.ext ?_ }
  · exact Functor.HomObj.ext (funext fun c => funext fun b => by
      ext p
      exact congrArg (fun m => m.app c b p.2) end₀)
  · exact Functor.HomObj.ext (funext fun c => funext fun b => by
      ext p
      exact congrArg (fun m => m.app c b p.2) end₁)

theorem not_homotopic_of_discrete :
    ¬ Superspace.Homotopic
      (IdInvolution.superspaceMap (θ := trivialInvolution (Discrete PUnit.{u + 1}))
        (η := trivialInvolution (Discrete (ULift.{u} Bool)))
        ((Functor.const _).obj ⟨⟨true⟩⟩) fun _ => rfl)
      (IdInvolution.superspaceMap (θ := trivialInvolution (Discrete PUnit.{u + 1}))
        (η := trivialInvolution (Discrete (ULift.{u} Bool)))
        ((Functor.const _).obj ⟨⟨false⟩⟩) fun _ => rfl) := by
  intro h
  let E := HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X
  let Q := (trivialInvolution (Discrete PUnit.{u + 1})).superspace.X
  let q : E.obj (op ⦋1⦌) := fun _ => edge 1
  let x : Q.obj (op ⦋1⦌) := pointEdge
  let q₀ : E.obj (op ⦋0⦌) := E.map (SimplexCategory.δ (1 : Fin 2)).op q
  let x₀ : Q.obj (op ⦋0⦌) := Q.map (SimplexCategory.δ (1 : Fin 2)).op x
  -- the value of a point of the mapping space at the base vertices
  let f : (Superspace.mapSpace (trivialInvolution (Discrete PUnit.{u + 1})).superspace
      (trivialInvolution (Discrete (ULift.{u} Bool))).superspace) _⦋0⦌ → Bool :=
    fun a => ((a.1.app (op ⦋0⦌) (𝟙 _) (q₀, x₀)).obj 0).as.down
  have h'' := congrArg (SSet.π₀.lift f fun a₀ a₁ e => by
    obtain ⟨e, he₀, he₁⟩ := e
    subst he₀ he₁
    have hq : E.map (SimplexCategory.δ (0 : Fin 2)).op q = q₀ :=
      funext fun _ => BZTwo_vertex_subsingleton _ _
    have hx : Q.map (SimplexCategory.δ (0 : Fin 2)).op x = x₀ := point_subsingleton _ _ _
    have n₁ := congrArg (fun m => m (q, x))
      (e.1.naturality (SimplexCategory.δ (1 : Fin 2)).op (𝟙 _))
    have n₀ := congrArg (fun m => m (q, x))
      (e.1.naturality (SimplexCategory.δ (0 : Fin 2)).op (𝟙 _))
    change e.1.app _ _ (E.map _ q, Q.map _ x) = _ at n₁ n₀
    rw [hq, hx] at n₀
    have hd := congrArg ULift.down
      (Discrete.eq_of_hom (ComposableArrows.hom (e.1.app (op ⦋1⦌) (𝟙 _) (q, x))))
    exact (congrArg (fun y => (y.obj 0).as.down) n₁).trans
      (hd.trans (congrArg (fun y => (y.obj 0).as.down) n₀).symm)) h
  simp only [SSet.π₀.lift_mk] at h''
  exact Bool.noConfusion h''

/-- Two points with the trivial action. -/
noncomputable abbrev twoPoints : Superspace.{u} :=
  (trivialInvolution (Discrete (ULift.{u} Bool))).superspace

/-- The map from the point to one of the two points. -/
noncomputable def pick (b : Bool) : point.{u} ⟶ twoPoints.{u} :=
  IdInvolution.superspaceMap ((Functor.const _).obj (Discrete.mk (ULift.up b))) fun _ => rfl

/-- The exchange of the two points. -/
noncomputable def swap : twoPoints.{u} ⟶ twoPoints.{u} :=
  IdInvolution.superspaceMap
    (Discrete.functor fun b : ULift.{u} Bool => Discrete.mk (ULift.up (!b.down)))
    fun _ => CategoryTheory.Functor.map_id _ _

theorem pick_swap : pick.{u} true ≫ swap = pick false := by
  ext n x
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- The constant map from two points to one of them. -/
noncomputable def constant (b : Bool) : twoPoints.{u} ⟶ twoPoints.{u} :=
  IdInvolution.superspaceMap ((Functor.const _).obj (Discrete.mk (ULift.up b))) fun _ => rfl

theorem constant_swap (b : Bool) : constant.{u} b ≫ swap = constant !b := by
  ext n x
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

theorem swap_constant (b : Bool) : swap.{u} ≫ constant b = constant b := by
  ext n x
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- Restriction puts the given map first: the exchange of two points restricted along the constant
map at one of them is constant at the other, and a constant map restricted along the exchange is
constant at the same point. -/
theorem mapSpacePre_constant (b : Bool) :
    (Superspace.mapSpacePre (constant.{u} b) twoPoints).app _ (Superspace.toMapSpace swap) =
      Superspace.toMapSpace (constant !b) ∧
    (Superspace.mapSpacePre swap.{u} twoPoints).app _ (Superspace.toMapSpace (constant b)) =
      Superspace.toMapSpace (constant b) := by
  rw [← constant_swap, ← mapSpacePre_vertex]
  exact ⟨rfl, (mapSpacePre_vertex _ _).trans (congrArg Superspace.toMapSpace (swap_constant b))⟩

/-- Composition puts the given map last: the exchange of two points followed by a constant map is
constant at the same point, and a constant map followed by the exchange is constant at the other. -/
theorem mapSpacePost_constant (b : Bool) :
    (Superspace.mapSpacePost twoPoints (constant.{u} b)).app _ (Superspace.toMapSpace swap) =
      Superspace.toMapSpace (constant b) ∧
    (Superspace.mapSpacePost twoPoints swap.{u}).app _ (Superspace.toMapSpace (constant b)) =
      Superspace.toMapSpace (constant !b) := by
  rw [← constant_swap, ← mapSpacePost_vertex]
  exact ⟨(mapSpacePost_vertex _ _).trans (congrArg Superspace.toMapSpace (swap_constant b)), rfl⟩

/-- Composition with the exchange exchanges the two components of the maps from the point. -/
theorem mapSpacePost_swap :
    SSet.mapπ₀ (Superspace.mapSpacePost point.{u} swap)
        (SSet.π₀.mk (Superspace.toMapSpace (pick true))) =
      SSet.π₀.mk (Superspace.toMapSpace (pick false)) ∧
    SSet.mapπ₀ (Superspace.mapSpacePost point.{u} swap)
        (SSet.π₀.mk (Superspace.toMapSpace (pick true))) ≠
      SSet.π₀.mk (Superspace.toMapSpace (pick true)) := by
  have h : SSet.mapπ₀ (Superspace.mapSpacePost point.{u} swap)
      (SSet.π₀.mk (Superspace.toMapSpace (pick true))) =
        SSet.π₀.mk (Superspace.toMapSpace (pick false)) := by
    rw [← pick_swap, ← mapSpacePost_vertex]
    rfl
  exact ⟨h, fun e => not_homotopic_of_discrete (e.symm.trans h)⟩

/-- Restriction of the identity of two points to one of them is the map picking that point,
whose component differs from that of the other. -/
theorem mapSpacePre_pick :
    SSet.mapπ₀ (Superspace.mapSpacePre (pick.{u} true) twoPoints)
        (SSet.π₀.mk (Superspace.toMapSpace (𝟙 twoPoints))) =
      SSet.π₀.mk (Superspace.toMapSpace (pick true)) ∧
    SSet.mapπ₀ (Superspace.mapSpacePre (pick.{u} true) twoPoints)
        (SSet.π₀.mk (Superspace.toMapSpace (𝟙 twoPoints))) ≠
      SSet.π₀.mk (Superspace.toMapSpace (pick false)) :=
  ⟨rfl, fun e => not_homotopic_of_discrete e⟩

section Value

variable {X Y : Superspace.{u}} [SSet.KanComplex Y.X]

/-- The value of a map of superspaces up to homotopy. -/
def value (a : (Superspace.mapSpace X Y) _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (p : (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X).obj c) : Y.X.obj c :=
  a.1.app c (c.unop.const ⦋0⦌ 0).op p

theorem value_eq (a : (Superspace.mapSpace X Y) _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (s : op ⦋0⦌ ⟶ c)
    (p : (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X).obj c) :
    a.1.app c s p = value a p := by
  obtain rfl : s = (c.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rfl

theorem value_map (a : (Superspace.mapSpace X Y) _⦋0⦌) {c d : SimplexCategoryᵒᵖ} (φ : c ⟶ d)
    (p : (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X).obj c) :
    value a ((HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X).map φ p) =
      Y.X.map φ (value a p) :=
  (value_eq a ((c.unop.const ⦋0⦌ 0).op ≫ φ) _).symm.trans
    (congrArg (fun m => m p) (a.1.naturality φ _))

end Value

/-- Any two maps of superspaces up to homotopy into the universal space are homotopic. -/
theorem mapSpace_universal_connected {X : Superspace.{u}}
    (a b : (Superspace.mapSpace X universal) _⦋0⦌) : SSet.π₀.mk a = SSet.π₀.mk b := by
  let e : (Superspace.mapSpace X universal) _⦋1⦌ :=
    ⟨{ app := fun c s => ↾fun p i => if s.unop.toOrderHom i = 0 then value a p i else value b p i
       naturality := fun {c d} φ s => by
         ext p
         funext i
         have ha := congrFun (value_map a φ p) i
         have hb := congrFun (value_map b φ p) i
         change (if s.unop.toOrderHom (φ.unop.toOrderHom i) = 0 then value a _ i else value b _ i) =
           BZTwo.{u}.X.map φ (if s.unop.toOrderHom (φ.unop.toOrderHom i) = 0 then
             value a p (φ.unop.toOrderHom i) else value b p (φ.unop.toOrderHom i))
         split
         · exact ha
         · exact hb },
      fun c s z p => by
        funext i
        have ha := congrFun (a.2 c (c.unop.const ⦋0⦌ 0).op z p) i
        have hb := congrFun (b.2 c (c.unop.const ⦋0⦌ 0).op z p) i
        change (if s.unop.toOrderHom i = 0 then value a _ i else value b _ i) =
          HigherCat.mulApp BZTwo.{u}.X z (if s.unop.toOrderHom i = 0 then
             value a p i else value b p i)
        split
        · exact ha
        · exact hb⟩
  have h₀ : (Superspace.mapSpace X universal).map (SimplexCategory.δ (1 : Fin 2)).op e = a := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun s => ?_))
    ext p
    refine Eq.trans ?_ (value_eq a s p).symm
    funext i
    change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom (s.unop.toOrderHom i) = 0 then
      value a p i else value b p i) = value a p i
    rw [Subsingleton.elim (α := Fin 1) (s.unop.toOrderHom i) 0]
    exact if_pos rfl
  have h₁ : (Superspace.mapSpace X universal).map (SimplexCategory.δ (0 : Fin 2)).op e = b := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun s => ?_))
    ext p
    refine Eq.trans ?_ (value_eq b s p).symm
    funext i
    change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom (s.unop.toOrderHom i) = 0 then
      value a p i else value b p i) = value b p i
    rw [Subsingleton.elim (α := Fin 1) (s.unop.toOrderHom i) 0]
    exact if_neg (by decide)
  exact ((congrArg SSet.π₀.mk h₀).symm.trans (SSet.π₀.sound (SSet.Edge.mk' e))).trans
    (congrArg SSet.π₀.mk h₁)

/-- The map from the universal space to the point. -/
noncomputable def collapse : universal.{u} ⟶ point where
  hom := { app := fun n => ↾fun _ => point.X.map (n.unop.const ⦋0⦌ 0).op
              (ComposableArrows.mk₀ (Discrete.mk PUnit.unit))
           naturality := fun _ m _ => by
             ext
             exact point_subsingleton m _ _ }
  isModHom := ⟨by
    ext n x
    exact point_subsingleton n _ _⟩

/-- Up to homotopy the identity of the universal space is the restriction of a map from the point,
although no map of superspaces leads from the point to the universal space. -/
theorem mapSpacePre_collapse :
    ∃ a : (Superspace.mapSpace point.{u} universal) _⦋0⦌,
      SSet.mapπ₀ (Superspace.mapSpacePre collapse universal) (SSet.π₀.mk a) =
        SSet.π₀.mk (Superspace.toMapSpace (𝟙 universal)) :=
  mapSpace_point_universal_nonempty.elim fun a => ⟨a, mapSpace_universal_connected _ _⟩

/-- The product of the universal space with a superspace. -/
noncomputable def cover (X : Superspace.{u}) : Superspace.{u} where
  X := HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X
  mod := HigherCat.tensorModObj BZTwo.X _ X.X

instance (X : Superspace.{u}) [SSet.KanComplex X.X] : SSet.KanComplex (cover X).X :=
  HigherCat.kanComplex_tensor universal.{u}.X X.X

/-- The projections of the product. -/
noncomputable def coverFst (X : Superspace.{u}) : cover X ⟶ universal where
  hom := fst _ _
  isModHom := ⟨by ext n x; rfl⟩

noncomputable def coverSnd (X : Superspace.{u}) : cover X ⟶ X where
  hom := snd _ _
  isModHom := ⟨by ext n x; rfl⟩

/-- Maps into the product are homotopic if their second components are. -/
theorem mapSpace_cover_eq {X Z : Superspace.{u}} [SSet.KanComplex Z.X]
    (a b : (Superspace.mapSpace X (cover Z)) _⦋0⦌)
    (h : SSet.π₀.mk ((Superspace.mapSpacePost X (coverSnd Z)).app _ a) =
      SSet.π₀.mk ((Superspace.mapSpacePost X (coverSnd Z)).app _ b)) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  let a₁ := (Superspace.mapSpacePost X (coverFst Z)).app (op ⦋0⦌) a
  let b₁ := (Superspace.mapSpacePost X (coverFst Z)).app (op ⦋0⦌) b
  let b₂ := (Superspace.mapSpacePost X (coverSnd Z)).app (op ⦋0⦌) b
  let P : Superspace.mapSpace X Z ⟶ Superspace.mapSpace X (cover Z) :=
    { app := fun n => ↾fun w => ⟨{
        app := fun c s => ↾fun p => (value a₁ p, w.1.app c s p)
        naturality := fun φ s => by
          ext p
          exact Prod.ext (value_map a₁ φ p) (congrArg (fun m => m p) (w.1.naturality φ s)) },
        fun c s z p => Prod.ext (a₁.2 c _ z p) (w.2 c s z p)⟩ }
  let Q : Superspace.mapSpace X universal ⟶ Superspace.mapSpace X (cover Z) :=
    { app := fun n => ↾fun w => ⟨{
        app := fun c s => ↾fun p => (w.1.app c s p, value b₂ p)
        naturality := fun φ s => by
          ext p
          exact Prod.ext (congrArg (fun m => m p) (w.1.naturality φ s)) (value_map b₂ φ p) },
        fun c s z p => Prod.ext (w.2 c s z p) (b₂.2 c _ z p)⟩ }
  have ha : P.app _ ((Superspace.mapSpacePost X (coverSnd Z)).app _ a) = a := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun s => ?_))
    ext p
    exact Prod.ext (value_eq a₁ s p).symm rfl
  have hb : Q.app _ b₁ = b := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun s => ?_))
    ext p
    exact Prod.ext rfl (value_eq b₂ s p).symm
  have hab : P.app _ b₂ = Q.app _ a₁ := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun s => ?_))
    ext p
    exact Prod.ext (value_eq a₁ s p).symm (value_eq b₂ s p)
  have hP := congrArg (SSet.mapπ₀ P) h
  have hQ := congrArg (SSet.mapπ₀ Q) (mapSpace_universal_connected a₁ b₁)
  exact (congrArg SSet.π₀.mk ha).symm.trans (hP.trans ((congrArg SSet.π₀.mk hab).trans
    (hQ.trans (congrArg SSet.π₀.mk hb))))

/-- On path components, restriction along `f` is the only family of maps that is natural in the
target and takes the identity to `f`. -/
theorem mapSpacePre_unique {X X' : Superspace.{u}} [SSet.KanComplex X'.X] (f : X ⟶ X')
    (Φ : ∀ (Y : Superspace.{u}) [SSet.KanComplex Y.X],
      Superspace.mapSpace X' Y ⟶ Superspace.mapSpace X Y)
    (hΦ : ∀ (Y Z : Superspace.{u}) [SSet.KanComplex Y.X] [SSet.KanComplex Z.X] (g : Y ⟶ Z),
      Φ Y ≫ Superspace.mapSpacePost X g = Superspace.mapSpacePost X' g ≫ Φ Z)
    (hf : SSet.mapπ₀ (Φ X') (SSet.π₀.mk (Superspace.toMapSpace (𝟙 X'))) =
      SSet.π₀.mk (Superspace.toMapSpace f))
    (Y : Superspace.{u}) [SSet.KanComplex Y.X] :
    SSet.mapπ₀ (Φ Y) = SSet.mapπ₀ (Superspace.mapSpacePre f Y) := by
  -- the identity of the product, as a map up to homotopy from `X'`
  let υ : (Superspace.mapSpace X' (cover X')) _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans (𝟙 _), fun _ _ _ _ => rfl⟩
  have hυ : SSet.π₀.mk ((Φ (cover X')).app _ υ) =
      SSet.π₀.mk ((Superspace.mapSpacePre f (cover X')).app _ υ) := by
    have h : SSet.π₀.mk ((Φ (cover X') ≫ Superspace.mapSpacePost X (coverSnd X')).app _ υ) =
        SSet.π₀.mk ((Superspace.mapSpacePost X' (coverSnd X') ≫ Φ X').app _ υ) :=
      congrArg (fun m => SSet.π₀.mk (m.app _ υ)) (hΦ _ _ (coverSnd X'))
    exact mapSpace_cover_eq _ _ (h.trans hf)
  ext c
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  -- `a` as a map of superspaces from the product
  let m : cover X' ⟶ Y :=
    { hom := { app := fun _ => ↾fun p => value a p
               naturality := fun _ _ φ => by
                 ext p
                 exact value_map a φ p }
      isModHom := (HigherCat.isModHom_iff_smulApp _ _ _ _).2 fun c z p => a.2 c _ z p }
  have hm : (Superspace.mapSpacePost X' m).app _ υ = a := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun s => ?_))
    ext p
    exact (value_eq a s p).symm
  have h : SSet.π₀.mk ((Superspace.mapSpacePost X' m ≫ Φ Y).app _ υ) =
      SSet.π₀.mk ((Φ (cover X') ≫ Superspace.mapSpacePost X m).app _ υ) :=
    congrArg (fun m => SSet.π₀.mk (m.app _ υ)) (hΦ _ _ m).symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hm]
  exact h.trans (congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X m)) hυ)

/-- Homotopic maps of superspaces are homotopic as maps of simplicial sets. -/
theorem plain_of_homotopic {X Y : Superspace.{u}} [SSet.KanComplex Y.X] {f g : X ⟶ Y}
    (h : Superspace.Homotopic f g) :
    SSet.π₀.mk (X := (ihom X.X).obj Y.X) (Functor.HomObj.ofNatTrans f.hom) =
      SSet.π₀.mk (Functor.HomObj.ofNatTrans g.hom) := by
  let p (c : SimplexCategoryᵒᵖ) : universal.{u}.X.obj c := fun _ =>
    ((Functor.const _).obj (SingleObj.star Parity.{u}) : ComposableArrows ParityCat.{u} _)
  let r : Superspace.mapSpace X Y ⟶ (ihom X.X).obj Y.X :=
    { app := fun n => ↾fun a =>
        { app := fun c b => ↾fun x => a.1.app c b (p c, x)
          naturality := fun φ b => by
            ext x
            exact congrArg (fun m => m (p _, x)) (a.1.naturality φ b) } }
  exact congrArg (SSet.mapπ₀ r) h

namespace Obstruction

/-- The element that a simplex of `Bℤ/2` gives to the path from the first vertex to another. -/
def level {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n) (j : Fin n.unop.len.succ) : ZMod 2 :=
  (@id Parity.{0} (z.map (homOfLE (Fin.zero_le j)))).down.toAdd

theorem level_map {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (z : BZTwo.{0}.X.obj n)
    (j : Fin m.unop.len.succ) :
    level (BZTwo.X.map φ z) j =
      level z (φ.unop.toOrderHom j) + level z (φ.unop.toOrderHom 0) := by
  have h := congrArg (fun w : Parity.{0} => w.down.toAdd)
    (z.map_comp (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0)))
      (homOfLE (φ.unop.toOrderHom.monotone (Fin.zero_le j))))
  have h' : level z (φ.unop.toOrderHom j) =
      level (BZTwo.X.map φ z) j + level z (φ.unop.toOrderHom 0) := h
  rw [h', add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The functions of three points that satisfy the equation of a cocycle. -/
def cocycles (ι : Type) : AddSubgroup (ι → ι → ι → ZMod 2) where
  carrier := {c | ∀ i j l m, c j l m + c i l m + c i j m + c i j l = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' {a b} ha hb i j l m := by
    have := congrArg₂ (· + ·) (ha i j l m) (hb i j l m)
    simp only [Pi.add_apply] at this ⊢
    linear_combination this
  neg_mem' {a} ha i j l m := by
    have := congrArg (- ·) (ha i j l m)
    simp only [Pi.neg_apply] at this ⊢
    linear_combination this

/-- The space `K(ℤ/2, 2)` with the trivial action. -/
noncomputable def secondSpace : Superspace.{0} where
  X := { obj := fun n => cocycles (Fin n.unop.len.succ)
         map := fun φ => ↾fun c => ⟨fun i j l => c.1 (φ.unop.toOrderHom i) (φ.unop.toOrderHom j)
           (φ.unop.toOrderHom l), fun _ _ _ _ => c.2 _ _ _ _⟩ }
  mod := { smul := snd _ _
           one_smul := by ext; rfl
           mul_smul := by ext; rfl }

noncomputable instance : SSet.KanComplex secondSpace.X :=
  letI (k : SimplexCategoryᵒᵖ) : AddCommGroup (secondSpace.X.obj k) :=
    inferInstanceAs (AddCommGroup (cocycles (Fin k.unop.len.succ)))
  SSet.kanComplex_of_addCommGroup _ fun _ _ _ => rfl

/-- The coboundary of a function of two points. -/
def coboundary {ι : Type} (b : ι → ι → ZMod 2) : cocycles ι :=
  ⟨fun i j l => b j l + b i l + b i j, fun i j l m => by
    linear_combination (b l m + b j m + b j l + b i m + b i l + b i j) *
      (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)⟩

/-- The constant map to `K(ℤ/2, 2)`. -/
noncomputable def zeroMap : universal.{0} ⟶ secondSpace where
  hom := { app := fun n => ↾fun _ => (0 : cocycles (Fin n.unop.len.succ)) }
  isModHom := ⟨rfl⟩

/-- The function of two vertices that takes the entry of the first on the path between them. -/
def potential {n : SimplexCategoryᵒᵖ} (e : universal.{0}.X.obj n) (i j : Fin n.unop.len.succ) :
    ZMod 2 :=
  level (e i) i + level (e i) j

theorem potential_map {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (e : universal.{0}.X.obj n)
    (i j : Fin m.unop.len.succ) :
    potential (universal.X.map φ e) i j =
      potential e (φ.unop.toOrderHom i) (φ.unop.toOrderHom j) := by
  have hi := level_map φ (e (φ.unop.toOrderHom i)) i
  have hj := level_map φ (e (φ.unop.toOrderHom i)) j
  refine (congrArg₂ (· + ·) hi hj).trans ?_
  unfold potential
  linear_combination level (e (φ.unop.toOrderHom i)) (φ.unop.toOrderHom 0) *
    (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

/-- The class of the universal space modulo the action, in degree two. -/
noncomputable def classMap : universal.{0} ⟶ secondSpace where
  hom := { app := fun n => ↾fun e => coboundary (potential e)
           naturality := fun n m φ => by
             ext e
             exact congrArg coboundary (funext fun i => funext fun j => potential_map φ e i j) }
  isModHom := ⟨by
    ext n ⟨w, e⟩
    refine Subtype.ext (funext fun i => funext fun j => funext fun l => ?_)
    have h : ∀ i j, potential (HigherCat.smulApp BZTwo.X universal.X w e) i j =
        level w i + level w j + potential e i j := fun i j => by
      have : ∀ k, level (HigherCat.smulApp BZTwo.X universal.X w e i) k =
          level w k + level (e i) k := fun _ => rfl
      unfold potential
      rw [this, this]
      ring
    change potential (HigherCat.smulApp BZTwo.X universal.X w e) j l +
      potential (HigherCat.smulApp BZTwo.X universal.X w e) i l +
      potential (HigherCat.smulApp BZTwo.X universal.X w e) i j =
        potential e j l + potential e i l + potential e i j
    rw [h, h, h]
    linear_combination (level w i + level w j + level w l) *
      (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)⟩

/-- As maps of simplicial sets the two maps are homotopic. -/
theorem zeroMap_classMap_plain :
    SSet.π₀.mk (X := (ihom universal.X).obj secondSpace.X)
        (Functor.HomObj.ofNatTrans zeroMap.hom) =
      SSet.π₀.mk (Functor.HomObj.ofNatTrans classMap.hom) := by
  let a : ((ihom universal.{0}.X).obj secondSpace.X) _⦋1⦌ :=
    { app := fun c s => ↾fun e => coboundary fun i j =>
        if s.unop.toOrderHom i = 0 then 0 else potential e i j
      naturality := fun {c d} φ s => by
        ext e
        refine congrArg coboundary (funext fun i => funext fun j => ?_)
        exact congrArg (ite _ _) (potential_map φ e i j) }
  have h (k : Fin 2) (c : SimplexCategoryᵒᵖ) (s : op ⦋0⦌ ⟶ c) (i : Fin c.unop.len.succ) :
      ((SimplexCategory.δ k).op ≫ s).unop.toOrderHom i = (SimplexCategory.δ k).toOrderHom 0 :=
    congrArg (SimplexCategory.δ k).toOrderHom
      (Subsingleton.elim (α := Fin 1) (s.unop.toOrderHom i) 0)
  refine SSet.π₀.sound { edge := a, src_eq := ?_, tgt_eq := ?_ }
  · refine Functor.HomObj.ext (funext fun c => funext fun s => ?_)
    ext e
    refine (congrArg coboundary (funext fun i => funext fun j => if_pos (h 1 c s i))).trans
      (Subtype.ext (funext fun i => funext fun j => funext fun l => ?_))
    exact (by simp : (0 : ZMod 2) + 0 + 0 = 0)
  · refine Functor.HomObj.ext (funext fun c => funext fun s => ?_)
    ext e
    exact congrArg coboundary (funext fun i => funext fun j => if_neg fun h₀ =>
      absurd ((h 0 c s i).symm.trans h₀) (by decide))

/-- The simplex of `Bℤ/2` with given differences on the paths between its vertices. -/
def ofLevel {n : ℕ} (L : Fin (n + 1) → ZMod 2) : BZTwo.{0}.X _⦋n⦌ :=
  { obj := fun _ => SingleObj.star Parity.{0}
    map := fun {i j} _ => (⟨Multiplicative.ofAdd (L i + L j)⟩ : Parity.{0})
    map_id := fun i => congrArg (fun x => (⟨Multiplicative.ofAdd x⟩ : Parity.{0}))
      (CharTwo.add_self_eq_zero (L i))
    map_comp := fun {i j k} _ _ => congrArg (fun x => (⟨Multiplicative.ofAdd x⟩ : Parity.{0}))
      (by linear_combination (-L j) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0) :
        L i + L k = L j + L k + (L i + L j)) }

theorem BZTwo_ext {n : ℕ} {x y : BZTwo.{0}.X _⦋n⦌}
    (h : ∀ (i j : Fin (n + 1)) (f : i ⟶ j), @id Parity.{0} (x.map f) = @id Parity.{0} (y.map f)) :
    x = y :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
    (h i j f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Differences of the entries of a triangle whose sides are equivalent to degenerate ones. -/
def sphereLevel : Fin 3 → Fin 3 → ZMod 2 :=
  ![![0, 0, 1], ![0, 0, 0], ![0, 1, 1]]

/-- A triangle of the universal space whose sides are trivial modulo the action. -/
def sphere : universal.{0}.X _⦋2⦌ := fun k => ofLevel (sphereLevel k)

/-- The degenerate triangle. -/
def constantTriangle : universal.{0}.X _⦋2⦌ := fun _ => ofLevel 0

theorem sphere_side (u : op ⦋2⦌ ⟶ op ⦋2⦌) (x : Fin 3) (hu : ∀ i, u.unop.toOrderHom i ≠ x) :
    universal.X.map u sphere =
      HigherCat.smulApp BZTwo.X universal.X
        (ofLevel fun j => sphereLevel (u.unop.toOrderHom 0) (u.unop.toOrderHom j))
        (universal.X.map u constantTriangle) := by
  have h : ∀ x k k' a b : Fin 3, k ≠ x → k' ≠ x → a ≠ x → b ≠ x →
      sphereLevel k a + sphereLevel k b = sphereLevel k' a + sphereLevel k' b + (0 + 0) := by
    decide
  exact funext fun i => BZTwo_ext fun j l _ =>
    congrArg (fun y => (⟨Multiplicative.ofAdd y⟩ : Parity.{0}))
      (h x _ (u.unop.toOrderHom 0) _ _ (hu i) (hu 0) (hu j) (hu l))

/-- The value of a homotopy at a triangle. -/
noncomputable def cell (a : (Superspace.mapSpace universal secondSpace) _⦋1⦌) (v : ⦋2⦌ ⟶ ⦋1⦌)
    (p : universal.{0}.X _⦋2⦌) : ZMod 2 :=
  (show cocycles (Fin 3) from a.1.app (op ⦋2⦌) v.op (p, p)).1 0 1 2

theorem cell_prism (a : (Superspace.mapSpace universal secondSpace) _⦋1⦌) (v : ⦋3⦌ ⟶ ⦋1⦌)
    (p : universal.{0}.X _⦋3⦌) :
    ∑ k : Fin 4, cell a (SimplexCategory.δ k ≫ v) (universal.X.δ k p) = 0 := by
  have h (k : Fin 4) : cell a (SimplexCategory.δ k ≫ v) (universal.X.δ k p) =
      (show cocycles (Fin 4) from a.1.app (op ⦋3⦌) v.op (p, p)).1 (k.succAbove 0)
        (k.succAbove 1) (k.succAbove 2) :=
    congrArg (fun f => (show cocycles (Fin 3) from f (p, p)).1 0 1 2)
      (a.1.naturality (SimplexCategory.δ k).op v.op)
  rw [Fin.sum_univ_four, h, h, h, h]
  exact (show cocycles (Fin 4) from a.1.app (op ⦋3⦌) v.op (p, p)).2 0 1 2 3

theorem cell_side (a : (Superspace.mapSpace universal secondSpace) _⦋1⦌) (v : ⦋2⦌ ⟶ ⦋1⦌)
    (u : op ⦋2⦌ ⟶ op ⦋2⦌) (x : Fin 3) (hu : ∀ i, u.unop.toOrderHom i ≠ x) :
    cell a v (universal.X.map u sphere) = cell a v (universal.X.map u constantTriangle) := by
  rw [sphere_side u x hu]
  exact congrArg (fun c : cocycles (Fin 3) => c.1 0 1 2) (a.2 (op ⦋2⦌) v.op _ (_, _))

/-- The values of a homotopy at the two triangles. -/
noncomputable def twoCells (a : (Superspace.mapSpace universal secondSpace) _⦋1⦌)
    (v : ⦋2⦌ ⟶ ⦋1⦌) : ZMod 2 :=
  cell a v sphere + cell a v constantTriangle

theorem twoCells_step (a : (Superspace.mapSpace universal secondSpace) _⦋1⦌) (k : Fin 3)
    (v : ⦋3⦌ ⟶ ⦋1⦌) :
    twoCells a (SimplexCategory.δ k.castSucc ≫ v) = twoCells a (SimplexCategory.δ k.succ ≫ v) := by
  have h := congrArg₂ (· + ·) (cell_prism a v (universal.X.σ k sphere))
    (cell_prism a v (universal.X.σ k constantTriangle))
  have hk : ∀ (k : Fin 3) (j : Fin 4), j ≠ k.castSucc ∧ j ≠ k.succ →
      ∀ i : Fin 3, k.predAbove (j.succAbove i) ≠ k.predAbove j := by
    decide
  simp only [← Finset.sum_add_distrib] at h
  rw [Fintype.sum_eq_add k.castSucc k.succ k.castSucc_lt_succ.ne fun j hj => ?_] at h
  · rw [SSet.δ_comp_σ_self_apply, SSet.δ_comp_σ_self_apply, SSet.δ_comp_σ_succ_apply,
      SSet.δ_comp_σ_succ_apply] at h
    exact CharTwo.add_eq_zero.1 (h.trans (add_zero 0))
  · have e (p : universal.{0}.X _⦋2⦌) : universal.X.δ j (universal.X.σ k p) =
        universal.X.map ((SimplexCategory.σ k).op ≫ (SimplexCategory.δ j).op) p :=
      (Functor.map_comp_apply universal.X _ _ p).symm
    rw [e, e, cell_side a _ ((SimplexCategory.σ k).op ≫ (SimplexCategory.δ j).op) (k.predAbove j)
      (hk k j hj)]
    exact CharTwo.add_self_eq_zero _

/-- The sum of the values at the two triangles. -/
noncomputable def obstruction (a : (Superspace.mapSpace universal secondSpace) _⦋0⦌) : ZMod 2 :=
  (show cocycles (Fin 3) from value a (sphere, sphere)).1 0 1 2 +
    (show cocycles (Fin 3) from value a (constantTriangle, constantTriangle)).1 0 1 2

theorem zeroMap_classMap_not_homotopic : ¬ Superspace.Homotopic zeroMap classMap := by
  intro h
  have h' := congrArg (SSet.π₀.lift obstruction fun a₀ a₁ e => by
    obtain ⟨e, he₀, he₁⟩ := e
    subst he₀ he₁
    have c (f g : ⦋2⦌ ⟶ ⦋1⦌) (h : ∀ i, f.toOrderHom i = g.toOrderHom i) :
        twoCells e f = twoCells e g :=
      congrArg _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))
    have h₀ := twoCells_step e 0 (SimplexCategory.mkHom ⟨![0, 1, 1, 1], by decide⟩)
    have h₁ := twoCells_step e 1 (SimplexCategory.mkHom ⟨![0, 0, 1, 1], by decide⟩)
    have h₂ := twoCells_step e 2 (SimplexCategory.mkHom ⟨![0, 0, 0, 1], by decide⟩)
    exact (c _ _ (by decide)).trans (h₂.symm.trans ((c _ _ (by decide)).trans
      (h₁.symm.trans ((c _ _ (by decide)).trans (h₀.symm.trans (c _ _ (by decide)))))))) h
  simp only [SSet.π₀.lift_mk] at h'
  exact absurd h' (by decide)

end Obstruction

/-- The converse fails: two maps from the universal space to `K(ℤ/2, 2)` with the trivial action
are homotopic as maps of simplicial sets, the universal space being contractible, and differ as
maps of superspaces by the class of the quotient. -/
theorem exists_plain_not_homotopic :
    ∃ (X Y : Superspace.{0}) (_ : SSet.KanComplex Y.X) (f g : X ⟶ Y),
      SSet.π₀.mk (X := (ihom X.X).obj Y.X) (Functor.HomObj.ofNatTrans f.hom) =
        SSet.π₀.mk (Functor.HomObj.ofNatTrans g.hom) ∧ ¬ Superspace.Homotopic f g :=
  ⟨universal, Obstruction.secondSpace, inferInstance, Obstruction.zeroMap, Obstruction.classMap,
    Obstruction.zeroMap_classMap_plain, Obstruction.zeroMap_classMap_not_homotopic⟩

end HigherFusion.SuperspaceSanity

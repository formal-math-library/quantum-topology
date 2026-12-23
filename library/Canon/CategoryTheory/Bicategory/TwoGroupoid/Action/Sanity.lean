import Canon.CategoryTheory.Bicategory.TwoGroupoid.Action
import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Canon.Models.TwoGroupoidActionModels

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace TwoGroupoidActionSanity

/-- The empty space is a homotopy 1-type (degenerate case: there is no basepoint to check). -/
theorem isOneType_empty : (TopCat.of PEmpty.{1}).IsOneType :=
  fun _ _ x => PEmpty.elim x

/-- Every discrete space is a homotopy 1-type: all its homotopy groups vanish, whatever the
number of path components. -/
theorem isOneType_of_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    (TopCat.of X).IsOneType := by
  intro k hk x
  have hk' : 1 < k := by exact_mod_cast hk
  have hb : (fun _ => 0 : Fin k → unitInterval) ∈ Cube.boundary (Fin k) :=
    ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hc : ∀ p : GenLoop (Fin k) X x, ∀ y, p y = x := fun p y =>
    (PreconnectedSpace.constant inferInstance p.1.continuous :
      p.1 y = p.1 (fun _ => 0)).trans (GenLoop.boundary p _ hb)
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  obtain rfl : p = q := GenLoop.ext p q fun y => (hc p y).trans (hc q y).symm
  exact Setoid.refl p

/-- The two-point discrete space, which is not path-connected, is a homotopy 1-type: being a
1-type imposes no connectivity. -/
theorem isOneType_bool : (TopCat.of Bool).IsOneType :=
  isOneType_of_discrete Bool

/-- A cube `I^k → ℝ/ℤ`, `k ≥ 2`, sending the boundary to `x₀` lifts to `ℝ` with value `x₀`
on the boundary: lift `p ∘ r` (`r : ℝᵏ → I^k` the retraction) through the covering `ℝ → ℝ/ℤ`
from the contractible `ℝᵏ`, restrict to `I^k`; on each face the lift takes values in the discrete
fibre `x₀ + ℤ`, and for `k ≥ 2` the faces connect every boundary point to the corner `0`. -/
theorem circle_genLoop_lift {k : ℕ} (hk : 2 ≤ k) (x₀ : ℝ)
    (p : GenLoop (Fin k) (AddCircle (1 : ℝ)) x₀) :
    ∃ g : C(Fin k → unitInterval, ℝ), (∀ c, (g c : AddCircle (1 : ℝ)) = p c) ∧
      ∀ c ∈ Cube.boundary (Fin k), g c = x₀ := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let r : C(Fin k → ℝ, Fin k → unitInterval) :=
    ⟨fun v i => Set.projIcc 0 1 zero_le_one (v i), by fun_prop⟩
  let ι : C(Fin k → unitInterval, Fin k → ℝ) := ⟨fun c i => c i, by fun_prop⟩
  have hri : ∀ c, r (ι c) = c := fun c => funext fun i => Set.projIcc_val zero_le_one (c i)
  have h0 : ∀ c ∈ Cube.boundary (Fin k), p c = (x₀ : AddCircle (1 : ℝ)) :=
    fun c hc => GenLoop.boundary p c hc
  have hr0 : r 0 ∈ Cube.boundary (Fin k) := ⟨⟨0, by omega⟩, Or.inl (by
    change Set.projIcc 0 1 zero_le_one 0 = 0
    exact Set.projIcc_left zero_le_one)⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (p.1.comp r) 0 x₀
    (by rw [ContinuousMap.comp_apply]; exact (h0 _ hr0).symm)
  let g : C(Fin k → unitInterval, ℝ) := F.comp ι
  have hg : ∀ c, (g c : AddCircle (1 : ℝ)) = p c := fun c => by
    have := congrFun hF (ι c)
    simp only [Function.comp_apply, ContinuousMap.comp_apply, hri] at this
    exact this
  let T : Set ℝ := Set.range fun n : ℤ => x₀ + n
  have hT : _root_.IsDiscrete T := by
    have : _root_.IsDiscrete (Set.univ : Set ℤ) := _root_.IsDiscrete.univ
    have h := this.image ((Homeomorph.addLeft x₀).isInducing.comp
      Int.isClosedEmbedding_coe_real.isInducing)
    rwa [Set.image_univ] at h
  have hmem : ∀ c ∈ Cube.boundary (Fin k), g c ∈ T := fun c hc => by
    have := (hg c).trans (h0 c hc)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 this.symm)
    exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩
  have hface : ∀ (i : Fin k) (a : unitInterval), (a = 0 ∨ a = 1) → ∀ c c',
      c i = a → c' i = a → g c = g c' := fun i a ha c c' hc hc' => by
    have hS : _root_.IsPreconnected
        (Set.range fun w : Fin k → unitInterval => Function.update w i a) :=
      isPreconnected_range (by fun_prop)
    refine hS.constant_of_mapsTo hT g.continuous.continuousOn ?_ ⟨c, ?_⟩ ⟨c', ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact hmem _ ⟨i, by dsimp only; rw [Function.update_self]; exact ha⟩
    · dsimp only; rw [← hc, Function.update_eq_self]
    · dsimp only; rw [← hc', Function.update_eq_self]
  refine ⟨g, hg, fun c ⟨i, hi⟩ => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  let z : Fin k → unitInterval := Function.update (fun _ => 0) i (c i)
  have h1 : g c = g z := hface i (c i) hi c z rfl (Function.update_self _ _ _)
  have h2 : g z = g (fun _ => 0) :=
    hface j 0 (Or.inl rfl) z _ (by simp [z, Function.update_of_ne hj]) rfl
  have h3 : g (fun _ => 0) = x₀ := by
    change F (ι fun _ => 0) = x₀
    convert hF0
    funext; rfl
  rw [h1, h2, h3]

/-- The circle `ℝ/ℤ` is a homotopy 1-type: for `k ≥ 2` two cubes `I^k → ℝ/ℤ` lift to `ℝ`, equal to
the same constant on the boundary, and the straight-line homotopy between the lifts, pushed down to
the circle, is a homotopy rel boundary (`πₖ(S¹) = 0`). A space with non-trivial `π₁`. -/
theorem isOneType_circle : (TopCat.of (AddCircle (1 : ℝ))).IsOneType := by
  intro k hk x
  have hk' : 2 ≤ k := by
    have : (1 : ℕ∞) < k := hk
    have := (Nat.one_lt_cast (α := ℕ∞)).1 this
    omega
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  obtain ⟨gp, hgp, hbp⟩ := circle_genLoop_lift hk' x₀ p
  obtain ⟨gq, hgq, hbq⟩ := circle_genLoop_lift hk' x₀ q
  refine ⟨{ toFun := fun tc => (((1 - (tc.1 : ℝ)) * gp tc.2 + tc.1 * gq tc.2 : ℝ) :
                AddCircle (1 : ℝ))
            continuous_toFun := cov.continuous.comp (by fun_prop)
            map_zero_left := fun c => by simp [hgp]
            map_one_left := fun c => by simp [hgq]
            prop' := fun t c hc => ?_ }⟩
  change ((((1 - (t : ℝ)) * gp c + t * gq c : ℝ)) : AddCircle (1 : ℝ)) = p.1 c
  rw [hbp c hc, hbq c hc]
  refine Eq.trans ?_ (GenLoop.boundary p c hc).symm
  congr 1
  ring

open scoped Topology in
/-- The loop `t ↦ [t]` around the circle is not null-homotopic (`π₁(S¹) ≠ 0`): its lift
to `ℝ` from `0` ends at `1`, the lift of the constant loop at `0`. -/
theorem not_subsingleton_pi_one_circle : ¬ Subsingleton (π_ 1 (AddCircle (1 : ℝ)) 0) := by
  intro hs
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let ℓ : GenLoop (Fin 1) (AddCircle (1 : ℝ)) 0 :=
    ⟨⟨fun c => (((c 0 : unitInterval) : ℝ) : AddCircle (1 : ℝ)),
      cov.continuous.comp (continuous_subtype_val.comp (continuous_apply 0))⟩, by
      rintro y ⟨i, hi | hi⟩ <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
        simp [hi, AddCircle.coe_period]⟩
  obtain ⟨H⟩ := Quotient.exact (hs.elim (Quotient.mk' ℓ) (Quotient.mk' GenLoop.const))
  let γ₀ : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t => ((t : ℝ) : AddCircle (1 : ℝ)), cov.continuous.comp continuous_subtype_val⟩
  have hrel : γ₀.HomotopicRel (ContinuousMap.const unitInterval 0) {0, 1} :=
    ⟨{ toFun := fun tx => H (tx.fst, fun _ => tx.snd)
       map_zero_left := fun _ => H.apply_zero _
       map_one_left := fun _ => H.apply_one _
       prop' := fun t y iH => H.prop' _ _ ⟨0, iH⟩ }⟩
  have hlift : ∀ {γ : C(unitInterval, AddCircle (1 : ℝ))} {g : unitInterval → ℝ}
      (hg : Continuous g) (hγ : ∀ t, γ t = g t) (h0 : γ 0 = ((0 : ℝ) : AddCircle (1 : ℝ)))
      (hg0 : g 0 = 0), cov.liftPath γ 0 h0 1 = g 1 := fun {γ} {g} hg hγ h0 hg0 =>
    congrFun (cov.eq_of_comp_eq (cov.liftPath γ 0 h0).continuous hg
      (by rw [cov.liftPath_lifts]; funext t; exact hγ t) 0
      ((cov.liftPath_zero γ 0 h0).trans hg0.symm)) 1
  have h₀ : γ₀ 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp [γ₀]
  have h₁ : (ContinuousMap.const unitInterval (0 : AddCircle (1 : ℝ))) 0 =
      ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 h₀ h₁
  rw [hlift (g := fun t : unitInterval => (t : ℝ)) continuous_subtype_val (fun _ => rfl) h₀ rfl,
    hlift (g := fun _ : unitInterval => (0 : ℝ)) continuous_const (fun _ => by simp) h₁ rfl] at key
  exact one_ne_zero key

/-- The circle is not a homotopy 0-type: `π₁(S¹, 0) ≠ 0`. With `isOneType_circle`, the truncation
level of `IsOneType` is exactly one (it separates 1-types from 0-types). -/
theorem not_isNType_zero_circle : ¬ (TopCat.of (AddCircle (1 : ℝ))).IsNType 0 :=
  fun h => not_subsingleton_pi_one_circle (h 1 (by norm_num) 0)

/-- The component at `c` of an invertible modification. -/
def appIso {K : Type u} [Bicategory.{w, v} K] {F F' : K ⥤ᵖ K} {σ τ : F ⟶ F'} (η : σ ≅ τ)
    (c : K) : σ.app c ≅ τ.app c where
  hom := η.hom.as.app c
  inv := η.inv.as.app c
  hom_inv_id := congrArg (fun m => m.as.app c) η.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app c) η.inv_hom_id

/-- In a homotopical action every `F_g` fixes each object up to equivalence: there is an
equivalence `c ⟶ F_g(c)`, the component of `id_K ⟶ F_g` (false for an action of `ℤ/2` swapping
two objects, which is a `GroupAction` landing outside `Aut₀`). -/
theorem homotopicalAction_exists_equiv {K : Type u} [Bicategory.{w, v} K] {G : Type u₁} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FundamentalTwoGroupoid.Coherent G]
    (ρ : HomotopicalAction K G) (g : G) (c : K) :
    ∃ e : c ⟶ (actObj ρ.toPseudofunctor g).obj c, (equivalenceClass K).mem e := by
  obtain ⟨σ, τ, ⟨η⟩, ⟨ε⟩⟩ := ρ.mem_identityComponent g
  exact ⟨σ.app c, τ.app c, ⟨appIso η c⟩, ⟨appIso ε c⟩⟩

instance (a b : PUnit.{1}) : Subsingleton (Path a b) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

instance {a b : PUnit.{1}} (p q : Path a b) : Subsingleton (Path p q) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- 2-tracks of the one-point space are unique. -/
theorem track_subsingleton {x y : FundamentalTwoGroupoid PUnit.{1}} (γ δ : x ⟶ y) :
    Subsingleton (γ ⟶ δ) :=
  inferInstanceAs (Subsingleton (Quot _))

/-- The coherence laws of `Π₂(pt)`. -/
instance coherent_punit : FundamentalTwoGroupoid.Coherent PUnit.{1} where
  id_whiskerLeft := by intros; exact (track_subsingleton _ _).elim _ _
  comp_whiskerLeft := by intros; exact (track_subsingleton _ _).elim _ _
  whiskerRight_id := by intros; exact (track_subsingleton _ _).elim _ _
  whiskerRight_comp := by intros; exact (track_subsingleton _ _).elim _ _
  whisker_assoc := by intros; exact (track_subsingleton _ _).elim _ _
  whisker_exchange := by intros; exact (track_subsingleton _ _).elim _ _
  pentagon := by intros; exact (track_subsingleton _ _).elim _ _
  triangle := by intros; exact (track_subsingleton _ _).elim _ _

/-- The terminal bicategory, with one object, one 1-cell and one 2-cell. -/
def Pt : Type := PUnit

/-- The unique 1-cell of `Pt`. -/
def PtHom : Type := PUnit

instance : Category.{0} PtHom where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance : Bicategory.{0, 0} Pt where
  Hom _ _ := PtHom
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := inferInstanceAs (Category PtHom)
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  associator _ _ _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  leftUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  rightUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := rfl
  comp_whiskerLeft _ _ _ _ _ := rfl
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := rfl
  whiskerRight_comp _ _ _ := rfl
  whisker_assoc _ _ _ _ _ := rfl
  whisker_exchange _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Any two parallel 1-cells of `Pt` are isomorphic. -/
def ptIso {a b : Pt} (f g : a ⟶ b) : f ≅ g := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- The unique strong transformation between pseudofunctors `Pt ⥤ᵖ Pt`. -/
def ptTrans (F G : Pt ⥤ᵖ Pt) : F ⟶ G where
  app _ := ⟨⟩
  naturality _ := ptIso _ _
  naturality_naturality _ := rfl
  naturality_id _ := rfl
  naturality_comp _ _ := rfl

/-- Any two strong transformations `Pt ⥤ᵖ Pt` are isomorphic. -/
def ptTransIso {F G : Pt ⥤ᵖ Pt} (σ τ : F ⟶ G) : σ ≅ τ where
  hom := ⟨⟨fun _ => ⟨⟩, fun _ => rfl⟩⟩
  inv := ⟨⟨fun _ => ⟨⟩, fun _ => rfl⟩⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Every strong transformation `Pt ⥤ᵖ Pt` is an equivalence. -/
theorem ptTrans_mem {F G : Pt ⥤ᵖ Pt} (σ : F ⟶ G) : (equivalenceClass (Pt ⥤ᵖ Pt)).mem σ :=
  ⟨ptTrans G F, ⟨ptTransIso _ _⟩, ⟨ptTransIso _ _⟩⟩

/-- The identity homomorphism is an auto-equivalence. -/
theorem autEquiv_nonempty (C : Type u) [Bicategory.{w, v} C] : Nonempty (AutEquiv C) := by
  have h : (Pseudofunctor.id C).comp (Pseudofunctor.id C) = Pseudofunctor.id C :=
    Category.id_comp (obj := Bicat.{w, v, u}) (X := Bicat.of C) (Y := Bicat.of C)
      (Pseudofunctor.id C)
  have e : Bicategory.Equivalent (C ⥤ᵖ C) (Pseudofunctor.id C)
      ((Pseudofunctor.id C).comp (Pseudofunctor.id C)) := by
    rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨⟨Pseudofunctor.id C, Pseudofunctor.id C, e, e⟩⟩

/-- The constant pseudofunctor `Π₂(pt) ⥤ᵖ Aut(Pt)` at an auto-equivalence. -/
def ptConst (E : AutEquiv Pt) : FundamentalTwoGroupoid PUnit.{1} ⥤ᵖ AutEquiv Pt where
  obj _ := E
  map _ := 𝟙 E
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The trivial action of the trivial group on the terminal bicategory. -/
def ptAction : GroupAction Pt PUnit.{1} where
  toPseudofunctor := ptConst (autEquiv_nonempty Pt).some
  tensorator _ _ := ptTrans _ _
  tensorator_mem _ _ := ptTrans_mem _
  unitor := ptTrans _ _
  unitor_mem := ptTrans_mem _
  tensoratorPath _ _ := ptTransIso _ _
  associativity _ _ _ _ := ptIso _ _
  leftUnitality _ _ := ptIso _ _
  rightUnitality _ _ := ptIso _ _
  tensoratorPath_track_left := by intros; rfl
  tensoratorPath_track_right := by intros; rfl
  associativity_naturality := by intros; rfl
  leftUnitality_naturality := by intros; rfl
  rightUnitality_naturality := by intros; rfl
  tensoratorPath_trans := by intros; rfl
  tensoratorPath_refl := by intros; rfl
  associativity_path := by intros; rfl
  leftUnitality_path := by intros; rfl
  rightUnitality_path := by intros; rfl
  associativity_assoc := by intros; rfl
  associativity_unit := by intros; rfl

/-- In the degenerate instance: the trivial action (`F_g = id`, the constant map
`BG → BAut₀(K)` at the basepoint) of the trivial group on the terminal bicategory is a
homotopical action. -/
theorem homotopicalAction_trivial : Nonempty (HomotopicalAction Pt PUnit.{1}) :=
  ⟨{ toGroupAction := ptAction
     mem_identityComponent := fun _ => ⟨ptTrans _ _, ptTrans_mem _⟩ }⟩

open HomotopyFixedPointSanity in
/-- In the explicit datum form, for every bicategory `K` and every topological group `G`:
the trivial action (`F_g = id_K` for every `g`, `χ` and `ι` the coherence cells of `K`; the
constant map `BG → BAut₀(K)` at the basepoint) is a homotopical action, `id_K ⟶ F_g` being the
identity transformation. -/
theorem homotopicalAction_trivial_forall (K : Type u) [Bicategory.{w, v} K] (G : Type u₁) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FundamentalTwoGroupoid.Coherent G] :
    ∃ A : HomotopicalAction K G, ∀ g : G, actObj A.toPseudofunctor g = Pseudofunctor.id K :=
  ⟨{ toGroupAction := trivActionG K G
     mem_identityComponent := fun _ => ⟨𝟙 _, (equivalenceClass _).id_mem _⟩ }, fun _ => rfl⟩

/-- The cyclic group `ℤ/2`, written multiplicatively, with the discrete topology. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

instance : TopologicalSpace Z2 := ⊥

instance : DiscreteTopology Z2 := ⟨rfl⟩

instance : IsTopologicalGroup Z2 := {}

/-- `ℤ/2` acting on `Bool`, the generator by negation. -/
def z2ActBool (g : Z2) (b : Bool) : Bool := if g = 1 then b else !b

/-- `g` acting on `h`'s action is `gh` acting. -/
theorem z2ActBool_comp (g h : Z2) (b : Bool) :
    z2ActBool g (z2ActBool h b) = z2ActBool (g * h) b := by
  revert g h b; decide

/-- The unit acts trivially. -/
theorem z2ActBool_one (b : Bool) : z2ActBool 1 b = b := by
  revert b; decide

/-- Every element acts by an involution. -/
theorem z2ActBool_invol (g : Z2) (b : Bool) : z2ActBool g (z2ActBool g b) = b := by
  revert g b; decide

/-- A path in the discrete group `ℤ/2` is constant. -/
theorem eq_of_path_z2 {g h : Z2} (γ : Path g h) : g = h := by
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rwa [γ.source, γ.target] at this

/-- The discrete 2-groupoid on two objects, `LocallyDiscrete (Discrete Bool)` (the
witness module's `TwoPt`). -/
abbrev LBool : Type := LocallyDiscrete (Discrete Bool)

instance lBool_subsingleton_hom (a b : LBool) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ => rfl⟩

/-- 2-cells of `LBool` are unique. -/
theorem lBool_hom₂_eq {a b : LBool} {f g : a ⟶ b} (η η' : f ⟶ g) : η = η' :=
  (LocallyDiscrete.subsingleton2Hom f g).elim η η'

/-- The 1-cell `a ⟶ b` of `LBool` between objects with the same label. -/
def lBoolHom {a b : LBool} (h : a.as.as = b.as.as) : a ⟶ b := ⟨⟨⟨h⟩⟩⟩

/-- Parallel 1-cells of `LBool` are isomorphic. -/
def lBoolIso {a b : LBool} (f g : a ⟶ b) : f ≅ g := eqToIso (Subsingleton.elim f g)

/-- The pseudofunctor `LBool ⥤ᵖ LBool` relabelling the objects by `o`. -/
def lBoolRelabel (o : Bool → Bool) : LBool ⥤ᵖ LBool where
  obj a := ⟨⟨o a.as.as⟩⟩
  map f := lBoolHom (congrArg o (Discrete.eq_of_hom f.as))
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  map₂_id := by intros; exact lBool_hom₂_eq _ _
  map₂_comp := by intros; exact lBool_hom₂_eq _ _
  mapId _ := lBoolIso _ _
  mapComp _ _ := lBoolIso _ _
  map₂_whisker_left := by intros; exact lBool_hom₂_eq _ _
  map₂_whisker_right := by intros; exact lBool_hom₂_eq _ _
  map₂_associator := by intros; exact lBool_hom₂_eq _ _
  map₂_left_unitor := by intros; exact lBool_hom₂_eq _ _
  map₂_right_unitor := by intros; exact lBool_hom₂_eq _ _

/-- The strong transformation between pseudofunctors into `LBool` agreeing on labels. -/
def lBoolTrans {B : Type} [Bicategory.{0, 0} B] {P Q : B ⥤ᵖ LBool}
    (h : ∀ a, (P.obj a).as.as = (Q.obj a).as.as) : P ⟶ Q where
  app a := lBoolHom (h a)
  naturality _ := lBoolIso _ _
  naturality_naturality := by intros; exact lBool_hom₂_eq _ _
  naturality_id := by intros; exact lBool_hom₂_eq _ _
  naturality_comp := by intros; exact lBool_hom₂_eq _ _

/-- Parallel strong transformations into `LBool` are isomorphic. -/
def lBoolModIso {B : Type} [Bicategory.{0, 0} B] {P Q : B ⥤ᵖ LBool} (σ τ : P ⟶ Q) : σ ≅ τ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => lBoolIso _ _) (fun _ => lBool_hom₂_eq _ _)

/-- Every strong transformation into `LBool` is a pseudo-natural equivalence. -/
theorem lBool_mem_equivalenceClass {B : Type} [Bicategory.{0, 0} B] {P Q : B ⥤ᵖ LBool}
    (σ : P ⟶ Q) : (equivalenceClass (B ⥤ᵖ LBool)).mem σ :=
  ⟨lBoolTrans fun a => (Discrete.eq_of_hom (σ.app a).as).symm, ⟨lBoolModIso _ _⟩,
    ⟨lBoolModIso _ _⟩⟩

/-- The relabelling by an involution is an equivalence of bicategories. -/
theorem lBoolRelabel_isEquivalence (o : Bool → Bool) (ho : ∀ b, o (o b) = b) :
    (lBoolRelabel o).IsEquivalence :=
  ⟨lBoolRelabel o,
    ⟨lBoolTrans fun a => (ho a.as.as).symm, lBoolTrans fun a => ho a.as.as, ⟨lBoolModIso _ _⟩,
      ⟨lBoolModIso _ _⟩⟩,
    ⟨lBoolTrans fun a => (ho a.as.as).symm, lBoolTrans fun a => ho a.as.as, ⟨lBoolModIso _ _⟩,
      ⟨lBoolModIso _ _⟩⟩⟩

/-- 2-cells of `Aut(LBool)` are unique. -/
theorem autLBool_hom₂_eq {F F' : AutEquiv LBool} {σ τ : F ⟶ F'} (Γ Γ' : σ ⟶ τ) : Γ = Γ' := by
  apply InducedBicategory.Hom₂.ext
  apply Pith.hom₂_ext
  exact Pseudofunctor.StrongTrans.homCategory.ext fun _ => lBool_hom₂_eq _ _

/-- The 1-cell of `Aut(LBool)` given by a strong transformation. -/
def autLBoolHom {F F' : AutEquiv LBool} (σ : F.toPseudofunctor ⟶ F'.toPseudofunctor) :
    F ⟶ F' :=
  InducedBicategory.mkHom ⟨⟨σ, lBool_mem_equivalenceClass σ⟩⟩

/-- Parallel 1-cells of `Aut(LBool)` are isomorphic. -/
def autLBoolIso {F F' : AutEquiv LBool} (σ τ : F ⟶ F') : σ ≅ τ where
  hom := ⟨⟨PredicateSubbicategory.isoMk (lBoolModIso _ _)⟩⟩
  inv := ⟨⟨PredicateSubbicategory.isoMk (lBoolModIso _ _)⟩⟩
  hom_inv_id := autLBool_hom₂_eq _ _
  inv_hom_id := autLBool_hom₂_eq _ _

/-- `F_g`, the relabelling of `LBool` by `g : ℤ/2`, as an object of `Aut(LBool)`. -/
def swapAut (g : Z2) : AutEquiv LBool :=
  ⟨lBoolRelabel (z2ActBool g), lBoolRelabel_isEquivalence _ (z2ActBool_invol g)⟩

/-- `Π₂(ℤ/2) ⥤ᵖ Aut(LBool)`, `g ↦ F_g` (paths in `ℤ/2` are constant). -/
def swapRho : FundamentalTwoGroupoid Z2 ⥤ᵖ AutEquiv LBool where
  obj g := swapAut g.as
  map γ := autLBoolHom (lBoolTrans fun a => by
    change z2ActBool _ a.as.as = z2ActBool _ a.as.as
    rw [eq_of_path_z2 γ.as])
  map₂ _ := (autLBoolIso _ _).hom
  map₂_id := by intros; exact autLBool_hom₂_eq _ _
  map₂_comp := by intros; exact autLBool_hom₂_eq _ _
  mapId _ := autLBoolIso _ _
  mapComp _ _ := autLBoolIso _ _
  map₂_whisker_left := by intros; exact autLBool_hom₂_eq _ _
  map₂_whisker_right := by intros; exact autLBool_hom₂_eq _ _
  map₂_associator := by intros; exact autLBool_hom₂_eq _ _
  map₂_left_unitor := by intros; exact autLBool_hom₂_eq _ _
  map₂_right_unitor := by intros; exact autLBool_hom₂_eq _ _

/-- The action of `ℤ/2` on `LBool` whose generator swaps the two objects; every law holds
because 2-cells of `LBool` are unique. -/
def swapAction : GroupAction LBool Z2 where
  toPseudofunctor := swapRho
  tensorator g h := lBoolTrans fun a => z2ActBool_comp g h a.as.as
  tensorator_mem _ _ := lBool_mem_equivalenceClass _
  unitor := lBoolTrans fun a => (z2ActBool_one a.as.as).symm
  unitor_mem := lBool_mem_equivalenceClass _
  tensoratorPath _ _ := lBoolModIso _ _
  associativity _ _ _ _ := lBoolIso _ _
  leftUnitality _ _ := lBoolIso _ _
  rightUnitality _ _ := lBoolIso _ _
  tensoratorPath_track_left := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_track_right := by intros; exact lBool_hom₂_eq _ _
  associativity_naturality := by intros; exact lBool_hom₂_eq _ _
  leftUnitality_naturality := by intros; exact lBool_hom₂_eq _ _
  rightUnitality_naturality := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_trans := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_refl := by intros; exact lBool_hom₂_eq _ _
  associativity_path := by intros; exact lBool_hom₂_eq _ _
  leftUnitality_path := by intros; exact lBool_hom₂_eq _ _
  rightUnitality_path := by intros; exact lBool_hom₂_eq _ _
  associativity_assoc := by intros; exact lBool_hom₂_eq _ _
  associativity_unit := by intros; exact lBool_hom₂_eq _ _

/-- The `Aut₀` condition excludes something: the action of `ℤ/2` on the discrete 2-groupoid on two
objects in which the generator swaps them is a `GroupAction` (a pointed map `Bℤ/2 → BAut(K)`) with
no homotopical action over it, since a 1-cell `c ⟶ F_gen(c)` would force `true = false`. -/
theorem exists_groupAction_not_homotopical :
    ∃ a : GroupAction LBool Z2, ¬ ∃ A : HomotopicalAction LBool Z2, A.toGroupAction = a := by
  refine ⟨swapAction, fun ⟨A, hA⟩ => ?_⟩
  obtain ⟨e, -⟩ := homotopicalAction_exists_equiv A (Multiplicative.ofAdd 1) ⟨⟨true⟩⟩
  rw [hA] at e
  have h : true = false := e.as.down.down
  exact Bool.noConfusion h

/-- The Hopf map is invariant under the circle action `(z, w) ↦ (i z, i w)`, i.e.
`(a, b, c, d) ↦ (-b, a, -d, c)`: its fibres are Hopf circles (`z w̄`, not `z w`). -/
theorem hopfMap_mul_I (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hq : q.1 = WithLp.toLp 2 ![-p.1 1, p.1 0, -p.1 3, p.1 2]) : hopfMap q = hopfMap p := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hopfMap, hq, -mul_eq_mul_left_iff] <;> ring

/-- `η(0, 0, 1, 0) = (-1, 0, 0)`: the point `(z, w) = (0, 1)` goes to the antipode of `η(e₀)`. -/
theorem hopfMap_e₂ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : p.1 = EuclideanSpace.single 2 1) : (hopfMap p).1 = -EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [hopfMap, hp]

/-- The Hopf map is based: `η(e₀) = e₀`. -/
theorem hopfMap_basepoint : hopfMap (sphereBasepoint 3) = sphereBasepoint 2 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hopfMap, sphereBasepoint]

/-- The quadratic refinement sends the fundamental class `[id_{S²}] ∈ π₂(S²)` to the Hopf class
`[η] ∈ π₃(S²)`. -/
theorem compHopf_fundamentalClass :
    SphereHomotopyClass.compHopf (x := sphereBasepoint 2)
      (Quotient.mk _ ⟨ContinuousMap.id _, rfl⟩) = Quotient.mk _ ⟨hopfMap, hopfMap_basepoint⟩ :=
  rfl

/-- The pushforward `f_* : π_n(X, x) → π_n(Y, y)` along a based continuous map. -/
def sphereMap {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (hf : f x = y) : SphereHomotopyClass n X x → SphereHomotopyClass n Y y :=
  Quotient.map (fun g => ⟨f.comp g.1, by rw [ContinuousMap.comp_apply, g.2, hf]⟩)
    fun _ _ h => h.comp_continuousMap f

/-- The class of the constant map at the basepoint. -/
def constClass (n : ℕ) {X : Type u} [TopologicalSpace X] (x : X) : SphereHomotopyClass n X x :=
  Quotient.mk _ ⟨ContinuousMap.const _ x, rfl⟩

/-- Degenerate case: `π_n` of the one-point space has exactly one element. -/
theorem sphereHomotopyClass_punit_subsingleton (n : ℕ) (x : PUnit.{u + 1}) :
    Subsingleton (SphereHomotopyClass n PUnit.{u + 1} x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound (by
    obtain rfl : f = g := Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    exact ContinuousMap.HomotopicRel.refl _)⟩

/-- `π_0(Bool, true)` has at least two elements: the constant map and the map `S⁰ → Bool`
sending `e₀` to `true` and `-e₀` to `false` are not homotopic rel `e₀` (the quotient does not
collapse everything). -/
theorem not_subsingleton_sphereHomotopyClass_zero_bool :
    ¬ Subsingleton (SphereHomotopyClass 0 Bool true) := by
  intro hs
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := {p | 0 < p.1 0}
  have hne : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, p.1 0 ≠ 0 := fun p h => by
    have hp := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, h, norm_zero] at hp
    norm_num at hp
  have hU : IsClopen U := by
    refine ⟨?_, isOpen_lt continuous_const (by fun_prop)⟩
    have : U = {p | 0 ≤ p.1 0} := Set.ext fun p =>
      show 0 < p.1 0 ↔ 0 ≤ p.1 0 from ⟨le_of_lt, fun h => lt_of_le_of_ne h (hne p).symm⟩
    rw [this]
    exact isClosed_le continuous_const (by fun_prop)
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, Bool) :=
    ⟨U.boolIndicator, (continuous_boolIndicator_iff_isClopen U).2 hU⟩
  have hg : g (sphereBasepoint 0) = true := (Set.mem_iff_boolIndicator _ _).1 (by
    change (0 : ℝ) < (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0
    simp)
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hq : g q = false := (Set.notMem_iff_boolIndicator _ _).1 (by
    change ¬ (0 : ℝ) < (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0
    simp)
  obtain ⟨H⟩ := Quotient.exact (hs.elim (constClass 0 true) (Quotient.mk _ ⟨g, hg⟩))
  have hc := PreconnectedSpace.constant inferInstance
    (show Continuous fun t : unitInterval => H (t, q) by fun_prop) (x := 0) (y := 1)
  simp only [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.HomotopyWith.apply_one,
    ContinuousMap.const_apply, hq] at hc
  exact Bool.noConfusion hc

/-- Naturality of the quadratic refinement in `X`: for a based map `f : (X, x) → (Y, y)`,
`f_* ∘ compHopf = compHopf ∘ f_*`. -/
theorem compHopf_sphereMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {y : Y} (f : C(X, Y)) (hf : f x = y) (α : SphereHomotopyClass 2 X x) :
    (sphereMap f hf α).compHopf = sphereMap f hf α.compHopf :=
  Quotient.inductionOn α fun _ => rfl

/-- The quadratic refinement sends the constant class of `π₂` to the constant class of `π₃`. -/
theorem compHopf_constClass {X : Type u} [TopologicalSpace X] (x : X) :
    (constClass 2 x).compHopf = constClass 3 x :=
  rfl

/-- The reflection `ρ(x, y, z) = (x, y, -z)` of `S²` in the plane through `e₀` orthogonal
to the third axis (a based map of degree `-1`). -/
def sphereReflect : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨WithLp.toLp 2 ![p.1 0, p.1 1, -p.1 2], by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_three] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, even_two, Even.neg_pow]
    linear_combination -h⟩
  continuous_toFun := by fun_prop

/-- `ρ` is based. -/
theorem sphereReflect_basepoint : sphereReflect (sphereBasepoint 2) = sphereBasepoint 2 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [sphereReflect, sphereBasepoint]

/-- The rotations of `S³` by the angle `π (1 - t)` in the `(b, d)`-plane, which fix `e₀`;
at `t = 0` this is `σ(a, b, c, d) = (a, -b, c, -d)`, at `t = 1` the identity. -/
def hopfRotation : C(unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun tp := ⟨WithLp.toLp 2 ![tp.2.1 0,
      Real.cos (Real.pi * (1 - tp.1)) * tp.2.1 1 - Real.sin (Real.pi * (1 - tp.1)) * tp.2.1 3,
      tp.2.1 2,
      Real.sin (Real.pi * (1 - tp.1)) * tp.2.1 1 + Real.cos (Real.pi * (1 - tp.1)) * tp.2.1 3], by
    have h := EuclideanSpace.real_norm_sq_eq tp.2.1
    rw [mem_sphere_zero_iff_norm.1 tp.2.2, Fin.sum_univ_four] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -h + (tp.2.1 1 ^ 2 + tp.2.1 3 ^ 2) *
      Real.sin_sq_add_cos_sq (Real.pi * (1 - tp.1))⟩
  continuous_toFun := by fun_prop

/-- `η ∘ σ = ρ ∘ η`. -/
theorem hopfMap_hopfRotation_zero (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfMap (hopfRotation (0, p)) = sphereReflect (hopfMap p) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hopfMap, hopfRotation, sphereReflect]
  ring

/-- The rotation at `t = 1` is the identity. -/
theorem hopfRotation_one (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfRotation (1, p) = p := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hopfRotation]

/-- The rotations fix `e₀`. -/
theorem hopfRotation_basepoint (t : unitInterval) :
    hopfRotation (t, sphereBasepoint 3) = sphereBasepoint 3 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hopfRotation, sphereBasepoint]

/-- Evenness of the quadratic refinement, `q(-α) = q(α)`: precomposing a based map
`α : S² → X` with the reflection `ρ` (which represents `-α`) does not change `compHopf`, because
`ρ ∘ η = η ∘ σ` and `σ` is homotopic to the identity rel `e₀` by rotations in the `(b, d)`-plane.
-/
theorem compHopf_comp_sphereReflect {X : Type u} [TopologicalSpace X] {x : X}
    (f : {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) // f (sphereBasepoint 2) = x}) :
    SphereHomotopyClass.compHopf (Quotient.mk _ ⟨f.1.comp sphereReflect, by
      rw [ContinuousMap.comp_apply, sphereReflect_basepoint]; exact f.2⟩) =
      SphereHomotopyClass.compHopf (Quotient.mk _ f) := by
  refine Quotient.sound ⟨{ toFun := fun tp => f.1 (hopfMap (hopfRotation tp))
                           continuous_toFun := by fun_prop
                           map_zero_left := fun p => ?_
                           map_one_left := fun p => ?_
                           prop' := fun t p hp => ?_ }⟩
  · change f.1 (hopfMap (hopfRotation (0, p))) = f.1 (sphereReflect (hopfMap p))
    rw [hopfMap_hopfRotation_zero]
  · change f.1 (hopfMap (hopfRotation (1, p))) = f.1 (hopfMap p)
    rw [hopfRotation_one]
  · obtain rfl := Set.mem_singleton_iff.1 hp
    change f.1 (hopfMap (hopfRotation (t, sphereBasepoint 3))) =
      f.1 (sphereReflect (hopfMap (sphereBasepoint 3)))
    rw [hopfRotation_basepoint, hopfMap_basepoint, sphereReflect_basepoint]

/-- The reflection `ρ` of `S²` (degree `-1`, the class `-ι₂` in `π₂(S²)`) and the identity of
`S²` (the class `ι₂`) have the same image under the quadratic refinement: `q(-ι₂) = q(ι₂) = [η]`.
-/
theorem compHopf_sphereReflect_eq_compHopf_id :
    SphereHomotopyClass.compHopf (x := sphereBasepoint 2)
        (Quotient.mk _ ⟨sphereReflect, sphereReflect_basepoint⟩) =
      SphereHomotopyClass.compHopf (Quotient.mk _ ⟨ContinuousMap.id _, rfl⟩) :=
  compHopf_comp_sphereReflect ⟨ContinuousMap.id _, rfl⟩

variable {k : Type w} [Field k]

section Models

open MonoidalCategory Limits
open scoped TwoGroupoidActionModels

/-- The degenerate homotopical action: the trivial group acting trivially on the terminal
bicategory. -/
def ptHomotopicalAction : HomotopicalAction Pt PUnit.{1} where
  toGroupAction := ptAction
  mem_identityComponent _ := ⟨ptTrans _ _, ptTrans_mem _⟩

/-- A degenerate homotopical action of the discrete group `ℤ/2` on the codiscrete 2-groupoid on
two objects (objects `Bool`, one 1-cell between any two objects) in which the generator swaps the
two objects: `F_gen` moves both objects; `K` is equivalent to the one-point 2-groupoid: any two
pseudofunctors into `K` are joined by an equivalence (`cBool_mem_equivalenceClass`), every strong
transformation into it is an equivalence, so the `Aut₀` clause holds for every datum and
`BG → BAut₀(K)` is null. Degenerate.
The notion of homotopical action follows Schommer-Pries, Dualizability in low-dimensional higher
category theory, §16, p. 34; the example itself is not taken from the source. -/
def swapHomotopicalAction :
    HomotopicalAction TwoGroupoidActionModels.CBool TwoGroupoidActionModels.Z2 where
  toGroupAction := TwoGroupoidActionModels.cSwapAction
  mem_identityComponent := TwoGroupoidActionModels.cSwapAction_mem_identityComponent

/-- Identification: `F_g` of `swapHomotopicalAction` relabels the objects by `g` acting on `Bool`
(the generator by negation). -/
theorem swapHomotopicalAction_actObj_obj (g : TwoGroupoidActionModels.Z2) (b : Bool) :
    (actObj swapHomotopicalAction.toPseudofunctor g).obj (⟨⟨b⟩⟩ : TwoGroupoidActionModels.CBool) =
      ⟨⟨TwoGroupoidActionModels.z2ActBool g b⟩⟩ := rfl

/-- Instance of `homotopicalAction_exists_equiv`, which holds of every homotopical action; not
evidence for this model: every `F_g` fixes each object up to an equivalence `c ⟶ F_g(c)`. -/
theorem swapHomotopicalAction_exists_equiv (g : TwoGroupoidActionModels.Z2)
    (c : TwoGroupoidActionModels.CBool) :
    ∃ e : c ⟶ (actObj swapHomotopicalAction.toPseudofunctor g).obj c,
      (equivalenceClass TwoGroupoidActionModels.CBool).mem e :=
  homotopicalAction_exists_equiv swapHomotopicalAction g c

/-- Identification, no separation: `F_gen` moves the object `true` to `false` (a strict remark:
`true` and `false` are equivalent in `K`). -/
theorem swapHomotopicalAction_sep :
    (actObj swapHomotopicalAction.toPseudofunctor (Multiplicative.ofAdd 1)).obj
        (⟨⟨true⟩⟩ : TwoGroupoidActionModels.CBool) ≠ ⟨⟨true⟩⟩ := by
  intro h
  change (⟨⟨false⟩⟩ : TwoGroupoidActionModels.CBool) = ⟨⟨true⟩⟩ at h
  exact Bool.noConfusion (congrArg (fun a : TwoGroupoidActionModels.CBool => a.as.as) h)

/-- The homotopical action of the discrete group `ℤ/2` on the 2-groupoid `B(ℤ/2)` with
tensorator the carry cocycle of the extension `ℤ/4`, not a coboundary
(`carryHomotopicalAction_not_coboundary`; the classification by `H²` is argued): every
`F_g = id_K`, so the `Aut₀` clause is met by the identity (the clause is redundant for connected
`G`, the source's case; argued, not formalized), and the tensorator `χ_{g,h}` has component the
carry cocycle.
The notion of homotopical action follows Schommer-Pries, Dualizability in low-dimensional higher
category theory, §17, p. 34; the example itself is not taken from the source. -/
def carryHomotopicalAction :
    HomotopicalAction TwoGroupoidActionModels.BZ2 TwoGroupoidActionModels.Z2 where
  toGroupAction := TwoGroupoidActionModels.carryAction
  mem_identityComponent := TwoGroupoidActionModels.carryAction_mem_identityComponent

/-- Identification: every `F_g` of `carryHomotopicalAction` is the identity of `B(ℤ/2)`, and the
tensorator `χ_{g,h}` has component `carry g h`. -/
theorem carryHomotopicalAction_ident (g h : TwoGroupoidActionModels.Z2) :
    actObj carryHomotopicalAction.toPseudofunctor g =
        Pseudofunctor.id TwoGroupoidActionModels.BZ2 ∧
      ((carryHomotopicalAction.tensorator g h).app
        (⟨SingleObj.star _⟩ : TwoGroupoidActionModels.BZ2)).as =
        TwoGroupoidActionModels.carry g h := ⟨rfl, rfl⟩

/-- Instance of `homotopicalAction_exists_equiv`, which holds of every homotopical action; not
evidence for this model: every `F_g` fixes the object of `B(ℤ/2)` up to an equivalence
`c ⟶ F_g(c)`. -/
theorem carryHomotopicalAction_exists_equiv (g : TwoGroupoidActionModels.Z2)
    (c : TwoGroupoidActionModels.BZ2) :
    ∃ e : c ⟶ (actObj carryHomotopicalAction.toPseudofunctor g).obj c,
      (equivalenceClass TwoGroupoidActionModels.BZ2).mem e :=
  homotopicalAction_exists_equiv carryHomotopicalAction g c

/-- Separation from the trivial action: the tensorator of `carryHomotopicalAction` at the
generator is not the identity 1-cell. -/
theorem carryHomotopicalAction_tensorator_ne :
    (carryHomotopicalAction.tensorator (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).app
      (⟨SingleObj.star _⟩ : TwoGroupoidActionModels.BZ2) ≠ 𝟙 _ := fun h => by
  have := congrArg TwoGroupoidActionModels.val h
  change TwoGroupoidActionModels.carry (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
    (1 : TwoGroupoidActionModels.Z2) at this
  revert this; unfold TwoGroupoidActionModels.carry; decide

/-- Separation up to re-choice of the data: the tensorator cocycle of `carryHomotopicalAction` is
not a coboundary, so no cochain `f` trivialises it. -/
theorem carryHomotopicalAction_not_coboundary :
    ¬ ∃ f : TwoGroupoidActionModels.Z2 → TwoGroupoidActionModels.Z2, ∀ g h,
      ((carryHomotopicalAction.tensorator g h).app
        (⟨SingleObj.star _⟩ : TwoGroupoidActionModels.BZ2)).as = f g * f h * (f (g * h))⁻¹ :=
  TwoGroupoidActionModels.carry_not_coboundary

/-- At the degenerate swap every 1-cell `c ⟶ c` is 2-isomorphic to the identity (`K ≃ pt`), so
the first conjunct of `conjHomotopicalAction_sep` fails at `swapHomotopicalAction`. -/
theorem swapHomotopicalAction_endo_iso_id (c : TwoGroupoidActionModels.CBool) (f : c ⟶ c) :
    Nonempty (f ≅ 𝟙 c) :=
  ⟨TwoGroupoidActionModels.cBoolIso _ _⟩

/-- A homotopical action whose own `Aut₀` clause is met in earnest: the discrete group `ℤ/2`
acting on `B(S₃)` (one object, 1-cells the elements of `S₃ = D₃`, only identity 2-cells), the
generator by `F_gen`, conjugation by the reflection `x` (a transposition), with tensorator and
unitor of component `1` (`x² = 1`). `F_gen ≠ id_K` on 1-cells
(`TwoGroupoidActionModels.conjD3_gen_r1`), and every strong transformation
`id_K ⟶ F_gen` has component `x` (`conjHomotopicalAction_app_eq`): its naturality is
`x s = (x s x) x`. `K` is not equivalent to the point (`conjHomotopicalAction_sep`).
`Out(S₃)` and `Z(S₃)` are trivial, so `Aut(K)` is contractible: every `GroupAction` on `K` meets
the clause, this action is equivalent to the trivial one, and `BG → BAut₀(K)` is null (argued,
not formalized).
The notion of homotopical action follows Schommer-Pries, Dualizability in low-dimensional higher
category theory, §17, p. 34; the example itself is not taken from the source. -/
def conjHomotopicalAction :
    HomotopicalAction TwoGroupoidActionModels.BD3 TwoGroupoidActionModels.Z2 where
  toGroupAction := TwoGroupoidActionModels.conjAction
  mem_identityComponent := TwoGroupoidActionModels.conjAction_mem_identityComponent

/-- Identification: `F_g` of `conjHomotopicalAction` applies `conjD3 g` to the element of a
1-cell (the generator conjugates by the reflection `x`). -/
theorem conjHomotopicalAction_map (g : TwoGroupoidActionModels.Z2)
    {c d : TwoGroupoidActionModels.BD3} (f : c ⟶ d) :
    ((actObj conjHomotopicalAction.toPseudofunctor g).map f).as =
      TwoGroupoidActionModels.conjD3 g f.as := rfl

/-- At the term: every strong transformation `id_K ⟶ F_gen` has component the reflection `x`
(the centre of `S₃` is trivial), so the `Aut₀` clause is met only by a non-identity component. -/
theorem conjHomotopicalAction_app_eq
    (σ : Pseudofunctor.id TwoGroupoidActionModels.BD3 ⟶
      actObj conjHomotopicalAction.toPseudofunctor (Multiplicative.ofAdd 1))
    (c : TwoGroupoidActionModels.BD3) : (σ.app c).as = TwoGroupoidActionModels.reflD3 := by
  apply TwoGroupoidActionModels.eq_reflD3_of_conj
  intro s
  exact congrArg (fun f => f.as) (LocallyDiscrete.eq_of_hom (σ.naturality (⟨s⟩ : c ⟶ c)).hom)

/-- Separation from the degenerate swap: `K = B(S₃)` is not equivalent to the point (argued from
this: its 1-cell `r 1` is not 2-isomorphic to the identity; false at `swapHomotopicalAction` by
`swapHomotopicalAction_endo_iso_id`), and no strong transformation `id_K ⟶ F_gen` has identity
component. -/
theorem conjHomotopicalAction_sep (c : TwoGroupoidActionModels.BD3) :
    (∃ f : c ⟶ c, ¬ Nonempty (f ≅ 𝟙 c)) ∧
      ∀ σ : Pseudofunctor.id TwoGroupoidActionModels.BD3 ⟶
        actObj conjHomotopicalAction.toPseudofunctor (Multiplicative.ofAdd 1), σ.app c ≠ 𝟙 c := by
  refine ⟨⟨⟨DihedralGroup.r 1⟩, fun ⟨e⟩ => ?_⟩, fun σ h => ?_⟩
  · have h1 := congrArg (fun f => f.as) (LocallyDiscrete.eq_of_hom e.hom)
    change (DihedralGroup.r 1 : TwoGroupoidActionModels.D3) = 1 at h1
    exact absurd h1 (by decide)
  · have h1 := conjHomotopicalAction_app_eq σ c
    rw [h] at h1
    change (1 : TwoGroupoidActionModels.D3) = DihedralGroup.sr 0 at h1
    exact absurd h1 (by decide)

end Models

end TwoGroupoidActionSanity

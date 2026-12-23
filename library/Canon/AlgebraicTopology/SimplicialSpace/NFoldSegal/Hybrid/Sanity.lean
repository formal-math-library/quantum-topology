import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid.Widening.CheckCompletionAgreement
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Sanity
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ComponentsInvariant
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

section

namespace Given_bb9d3ebd

namespace GivenExample

def target : Prop :=
    ∃ (n : Nat)
      (X : CategoryTheory.NFoldSimplicialObject.{0, 1} n DeltaGenerated.{0}),
      LE.le.{0} 2 n ∧
      ∃ (s : CategoryTheory.NFoldSimplicialObject.SegalCoreflection.{0} X),
      (open CategoryTheory in
        (∀ (p : Fin n) (k : Fin n → SimplexCategoryᵒᵖ), CategoryTheory.SimplicialObject.IsSegalSpace
          (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ X ⋙
            DeltaGenerated.deltaGeneratedToTop)) ∧
        ¬ IsIso ((CategoryTheory.NFoldSimplicialObject.levelwiseWeakEquivalences n).Q.map s.map))

end GivenExample

namespace GivenExampleSol

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology Topology.Homotopy

section Abstract

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If `G : C ⥤ D` inverts `W`, and `η`, `ε` are a unit and a counit for `G`, `F` satisfying the
triangle identity on objects `F.obj T`, then bijectivity of `(· ≫ ι)` on `G.obj Y ⟶ -` implies
bijectivity of `(· ≫ Q (F ι))` on morphisms out of `Q Y` in the localized category. -/
theorem bij_of_adj (W : MorphismProperty C) (G : C ⥤ D) (F : D ⥤ C) (hG : W.IsInvertedBy G)
    (η : 𝟭 C ⟶ G ⋙ F) (ε : F ⋙ G ⟶ 𝟭 D)
    (tri : ∀ T : D, η.app (F.obj T) ≫ F.map (ε.app T) = 𝟙 (F.obj T))
    {R S : D} (ι : R ⟶ S) (Y : C)
    (hbij : Function.Bijective (fun h : G.obj Y ⟶ R => h ≫ ι)) :
    Function.Bijective (fun g : W.Q.obj Y ⟶ W.Q.obj (F.obj R) => g ≫ W.Q.map (F.map ι)) := by
  let G' : W.Localization ⥤ D := Localization.lift G hG W.Q
  let e : W.Q ⋙ G' ≅ G := Localization.fac G hG W.Q
  let τ : 𝟭 W.Localization ⟶ G' ⋙ F ⋙ W.Q :=
    Localization.liftNatTrans W.Q W W.Q (G ⋙ F ⋙ W.Q) (𝟭 _) (G' ⋙ F ⋙ W.Q)
      { app := fun Y => W.Q.map (η.app Y)
        naturality := fun X Y f => by
          have := η.naturality f
          simp only [Functor.id_map, Functor.comp_map] at this ⊢
          rw [← W.Q.map_comp, this, W.Q.map_comp] }
  have hτ : ∀ Y : C, τ.app (W.Q.obj Y) = W.Q.map (η.app Y) ≫ W.Q.map (F.map (e.inv.app Y)) := by
    intro Y
    simp [τ, e, Localization.fac]
    rfl
  let φ : ∀ T : D, (W.Q.obj Y ⟶ W.Q.obj (F.obj T)) → (G.obj Y ⟶ T) := fun T g =>
    e.inv.app Y ≫ G'.map g ≫ e.hom.app (F.obj T) ≫ ε.app T
  let ψ : ∀ T : D, (G.obj Y ⟶ T) → (W.Q.obj Y ⟶ W.Q.obj (F.obj T)) := fun T h =>
    W.Q.map (η.app Y ≫ F.map h)
  have hψφ : ∀ (T : D) (g : W.Q.obj Y ⟶ W.Q.obj (F.obj T)), ψ T (φ T g) = g := by
    intro T g
    have nat := τ.naturality g
    simp only [Functor.id_map, Functor.comp_map, hτ, Category.assoc] at nat
    have nat' := congrArg
      (fun k => k ≫ W.Q.map (F.map (e.hom.app (F.obj T))) ≫ W.Q.map (F.map (ε.app T))) nat
    simp only [Category.assoc] at nat'
    simp only [ψ, φ, Functor.map_comp]
    rw [← nat']
    rw [← W.Q.map_comp_assoc (F.map (e.inv.app (F.obj T))), ← F.map_comp, Iso.inv_hom_id_app,
      F.map_id, W.Q.map_id, Category.id_comp, ← W.Q.map_comp, tri]
    exact (congrArg (fun k => g ≫ k) (W.Q.map_id (F.obj T))).trans (Category.comp_id g)
  have hφ : ∀ g : W.Q.obj Y ⟶ W.Q.obj (F.obj R), φ S (g ≫ W.Q.map (F.map ι)) = φ R g ≫ ι := by
    intro g
    have h1 := e.hom.naturality (F.map ι)
    have h2 := ε.naturality ι
    simp only [Functor.comp_map, Functor.id_map] at h1 h2
    simp only [φ, Functor.map_comp, Category.assoc]
    rw [reassoc_of% h1, h2]
  have hψ : ∀ h : G.obj Y ⟶ R, ψ S (h ≫ ι) = ψ R h ≫ W.Q.map (F.map ι) := by
    intro h
    simp only [ψ, Functor.map_comp, Category.assoc]
  constructor
  · intro g₁ g₂ h
    have h' : φ R g₁ ≫ ι = φ R g₂ ≫ ι := by rw [← hφ, ← hφ]; exact congrArg (φ S) h
    have := hbij.1 h'
    rw [← hψφ R g₁, ← hψφ R g₂, this]
  · intro g
    obtain ⟨h', hh'⟩ := hbij.2 (φ S g)
    change h' ≫ ι = φ S g at hh'
    refine ⟨ψ R h', ?_⟩
    show ψ R h' ≫ W.Q.map (F.map ι) = g
    rw [← hψ, hh', hψφ]

/-- A morphism whose image under a `W`-inverting functor is not invertible does not become
invertible in the localization. -/
theorem not_isIso_of_lift (W : MorphismProperty C) (G : C ⥤ D) (hG : W.IsInvertedBy G)
    {X Y : C} (f : X ⟶ Y) (h : ¬ IsIso (G.map f)) : ¬ IsIso (W.Q.map f) := by
  intro hf
  apply h
  let G' : W.Localization ⥤ D := Localization.lift G hG W.Q
  let e : W.Q ⋙ G' ≅ G := Localization.fac G hG W.Q
  have : IsIso ((W.Q ⋙ G').map f) := by
    rw [Functor.comp_map]
    infer_instance
  exact (NatIso.isIso_map_iff e f).1 this

end Abstract

/-- Paths in a discrete space are constant. -/
theorem eq_of_path {T : Type} [TopologicalSpace T] [DiscreteTopology T] {x y : T}
    (p : Path x y) : x = y := by
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) p.continuous
    (x := 0) (y := 1)
  simpa using h

theorem eq_of_path_bot {T : Type} {x y : T} (p : @Path T ⊥ x y) : x = y :=
  @eq_of_path T ⊥ (@DiscreteTopology.mk T ⊥ rfl) x y p

/-- The set of path components, as a functor. -/
def pi0 : DeltaGenerated.{0} ⥤ Type where
  obj X := ZerothHomotopy X
  map {X Y} f := ↾(ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f.hom.hom)
    fun _ _ p => ZerothHomotopy.sound (p.map f.hom.hom.continuous))
  map_id X := by
    ext z
    induction z using ZerothHomotopy.rec
    rfl
  map_comp f g := by
    ext z
    induction z using ZerothHomotopy.rec
    rfl

/-- A type with its discrete topology, as a Delta-generated space. -/
def disc : Type ⥤ DeltaGenerated.{0} :=
  ObjectProperty.lift _ TopCat.discrete (fun T => by
    rw [TopCat.generatedBy_def]
    exact IsGeneratedBy.iff_le_generatedBy.2 bot_le)

/-- The projection to the set of path components is locally constant, since Delta-generated
spaces are locally path-connected. -/
theorem continuous_mk (Y : DeltaGenerated.{0}) :
    @Continuous Y (ZerothHomotopy Y) _ ⊥ ZerothHomotopy.mk := by
  have h : (inferInstance : TopologicalSpace (ZerothHomotopy Y)) = ⊥ := DiscreteTopology.eq_bot
  rw [← h]
  exact ZerothHomotopy.isQuotientMap_mk.continuous

/-- The unit `Y ⟶ disc (pi0 Y)`. -/
def eta0 : 𝟭 DeltaGenerated.{0} ⟶ pi0 ⋙ disc where
  app Y := ObjectProperty.homMk (@TopCat.ofHom Y (ZerothHomotopy Y) _ ⊥
    (@ContinuousMap.mk Y (ZerothHomotopy Y) _ ⊥ ZerothHomotopy.mk (continuous_mk Y)))
  naturality X Y f := by
    ext x
    rfl

/-- The counit `pi0 (disc T) ⟶ T`. -/
def eps0 : disc ⋙ pi0 ⟶ 𝟭 Type where
  app T := ↾(@ZerothHomotopy.lift T ⊥ T id (fun _ _ p => eq_of_path_bot p))
  naturality X Y f := by
    ext z
    induction z using ZerothHomotopy.rec
    rfl

theorem tri0 (T : Type) : eta0.app (disc.obj T) ≫ disc.map (eps0.app T) = 𝟙 (disc.obj T) := by
  ext x
  show (disc.map (eps0.app T)).hom.hom ((eta0.app (disc.obj T)).hom.hom x) = x
  show (eps0.app T) (ZerothHomotopy.mk x) = x
  rfl

/-- The indexing category of bisimplicial objects. -/
abbrev II := Fin 2 → SimplexCategoryᵒᵖ

/-- Levelwise path components. -/
def Pi0 : (II ⥤ DeltaGenerated.{0}) ⥤ (II ⥤ Type) := (Functor.whiskeringRight II _ _).obj pi0

/-- Levelwise discrete spaces. -/
def Disc : (II ⥤ Type) ⥤ (II ⥤ DeltaGenerated.{0}) := (Functor.whiskeringRight II _ _).obj disc

def eta : 𝟭 (II ⥤ DeltaGenerated.{0}) ⟶ Pi0 ⋙ Disc where
  app Y :=
    { app := fun i => eta0.app (Y.obj i)
      naturality := fun i j f => eta0.naturality (Y.map f) }
  naturality Y Y' f := by
    ext i : 2
    exact eta0.naturality (f.app i)

def eps : Disc ⋙ Pi0 ⟶ 𝟭 (II ⥤ Type) where
  app T :=
    { app := fun i => eps0.app (T.obj i)
      naturality := fun i j f => eps0.naturality (T.map f) }
  naturality T T' f := by
    ext i : 2
    exact eps0.naturality (f.app i)

theorem tri (T : II ⥤ Type) : eta.app (Disc.obj T) ≫ Disc.map (eps.app T) = 𝟙 (Disc.obj T) := by
  ext i : 2
  exact tri0 (T.obj i)

theorem Pi0_inverts : (NFoldSimplicialObject.levelwiseWeakEquivalences 2).IsInvertedBy Pi0 := by
  intro Y Y' f hf
  have : ∀ i, IsIso ((Pi0.map f).app i) := fun i => by
    show IsIso (pi0.map (f.app i))
    rw [isIso_iff_bijective]
    exact (hf i).1
  exact NatIso.isIso_of_isIso_app _

/-- The bisimplicial set `(k, l) ↦ Bool^(l+1)`. -/
def SS : II ⥤ Type where
  obj k := Fin ((k 1).unop.len + 1) → Bool
  map {k k'} f := ↾(fun x => x ∘ (f 1).unop.toOrderHom)
  map_id k := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- The constant bisimplicial set `Bool`. -/
def RR : II ⥤ Type := (Functor.const II).obj Bool

/-- The diagonal maps `Bool → Bool^(l+1)`. -/
def iota : RR ⟶ SS where
  app k := ↾(fun b _ => b)
  naturality k k' f := by ext b; rfl

/-- Under the hypothesis `H` (every element of `P` becomes, after restriction along a map which
is surjective on vertices in the second direction, the image of an element living over `⦋0⦌` in
the second direction), every map `P ⟶ SS` factors uniquely through the diagonal. -/
theorem key_bij (P : II ⥤ Type)
    (H : ∀ (k : II) (y : P.obj k), ∃ (A B : II) (ψ : A ⟶ B) (d : k ⟶ B) (z : P.obj A),
      P.map ψ z = P.map d y ∧ Function.Surjective (d 1).unop.toOrderHom ∧
      (∀ i i', (ψ 1).unop.toOrderHom i = (ψ 1).unop.toOrderHom i')) :
    Function.Bijective (fun h : P ⟶ RR => h ≫ iota) := by
  have hnat : ∀ (h : P ⟶ SS) {k k' : II} (f : k ⟶ k') (y : P.obj k)
      (i : Fin ((k' 1).unop.len + 1)),
      h.app k' (P.map f y) i = h.app k y ((f 1).unop.toOrderHom i) := by
    intro h k k' f y i
    have n1 := congrArg (fun g => g y) (h.naturality f)
    exact congrFun n1 i
  have const : ∀ (h : P ⟶ SS) (k : II) (y : P.obj k) (j j' : Fin ((k 1).unop.len + 1)),
      h.app k y j = h.app k y j' := by
    intro h k y j j'
    obtain ⟨A, B, ψ, d, z, hz, hd, hψ⟩ := H k y
    obtain ⟨i, rfl⟩ := hd j
    obtain ⟨i', rfl⟩ := hd j'
    rw [← hnat h d y i, ← hnat h d y i', ← hz, hnat h ψ z i, hnat h ψ z i', hψ i i']
  constructor
  · intro h₁ h₂ heq
    ext k y
    have := congrArg (fun h : P ⟶ SS => h.app k y 0) heq
    exact this
  · intro h
    refine ⟨{ app := fun k => ↾(fun y => h.app k y 0), naturality := ?_ }, ?_⟩
    · intro k k' f
      ext y
      show h.app k' (P.map f y) 0 = h.app k y 0
      rw [hnat h f y 0]
      exact const h k y _ _
    · ext k y
      funext j
      show h.app k y 0 = h.app k y j
      exact const h k y 0 j

/-- The hypothesis of `key_bij` holds for the levelwise path components of a 2-fold Segal
space, by essential constancy of `Y_{0,•}`. -/
theorem H_of_segal (Y : II ⥤ DeltaGenerated.{0}) (hY : NFoldSimplicialObject.IsSegalSpace Y)
    (k : II) (y : (Pi0.obj Y).obj k) :
    ∃ (A B : II) (ψ : A ⟶ B) (d : k ⟶ B) (z : (Pi0.obj Y).obj A),
      (Pi0.obj Y).map ψ z = (Pi0.obj Y).map d y ∧ Function.Surjective (d 1).unop.toOrderHom ∧
      (∀ i i', (ψ 1).unop.toOrderHom i = (ψ 1).unop.toOrderHom i') := by
  have hW := hY.2 0 k k
  let G : ∀ j : Fin 2, II ⥤ SimplexCategoryᵒᵖ := fun j =>
    if j < 0 then (Functor.const _).obj (k j) else if j = 0 then
      (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j
  let φ : (fun _ => op ⦋0⦌ : II) ⟶ k := fun j => (SimplexCategory.const (k j).unop ⦋0⦌ 0).op
  let d : k ⟶ (Functor.pi' G).obj k := fun j =>
    match j with
    | 0 => (SimplexCategory.const ⦋0⦌ (k 0).unop 0).op
    | 1 => 𝟙 (k 1)
  have hsurj := (hW.1).2 ((Pi0.obj Y).map d y)
  obtain ⟨z, hz⟩ := hsurj
  refine ⟨(Functor.pi' G).obj (fun _ => op ⦋0⦌), (Functor.pi' G).obj k, (Functor.pi' G).map φ,
    d, z, hz, ?_, ?_⟩
  · intro i
    exact ⟨i, rfl⟩
  · intro i i'
    exact Subsingleton.elim (α := Fin 1) _ _

/-- Isomorphisms of Delta-generated spaces are weak homotopy equivalences. -/
theorem weq_of_isIso {X Y : DeltaGenerated.{0}} (f : X ⟶ Y) [IsIso f] :
    DeltaGenerated.weakHomotopyEquivalences f := by
  have hgf : ∀ x, (inv f).hom.hom (f.hom.hom x) = x := fun x =>
    congrArg (fun k : X ⟶ X => k.hom.hom x) (IsIso.hom_inv_id f)
  have hfg : ∀ y, f.hom.hom ((inv f).hom.hom y) = y := fun y =>
    congrArg (fun k : Y ⟶ Y => k.hom.hom y) (IsIso.inv_hom_id f)
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b h
    induction a using ZerothHomotopy.rec with | _ a =>
    induction b using ZerothHomotopy.rec with | _ b =>
    have h' : ZerothHomotopy.mk (f.hom.hom a) = ZerothHomotopy.mk (f.hom.hom b) := h
    obtain ⟨p⟩ := Quotient.exact h'
    have q := p.map (inv f).hom.hom.continuous
    rw [hgf, hgf] at q
    exact ZerothHomotopy.sound q
  · intro b
    induction b using ZerothHomotopy.rec with | _ b =>
    refine ⟨ZerothHomotopy.mk ((inv f).hom.hom b), ?_⟩
    show ZerothHomotopy.mk (f.hom.hom ((inv f).hom.hom b)) = ZerothHomotopy.mk b
    rw [hfg]
  · intro a b
    induction a using Quotient.inductionOn with | _ p =>
    induction b using Quotient.inductionOn with | _ q =>
    intro h
    have h' := Quotient.exact h
    have h'' : (f.hom.hom.comp p.1).HomotopicRel (f.hom.hom.comp q.1)
        (Cube.boundary (Fin n)) := h'
    have h3 := h''.comp_continuousMap (inv f).hom.hom
    have e1 : (inv f).hom.hom.comp (f.hom.hom.comp p.1) = p.1 := by
      ext t
      exact hgf _
    have e2 : (inv f).hom.hom.comp (f.hom.hom.comp q.1) = q.1 := by
      ext t
      exact hgf _
    rw [e1, e2] at h3
    exact Quotient.sound h3
  · intro b
    induction b using Quotient.inductionOn with | _ q =>
    have hq : ∀ y ∈ Cube.boundary (Fin n), ((inv f).hom.hom.comp q.1) y = x := by
      intro y hy
      show (inv f).hom.hom (q.1 y) = x
      rw [q.2 y hy, hgf]
    refine ⟨Quotient.mk _ ⟨(inv f).hom.hom.comp q.1, hq⟩, ?_⟩
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    ext t
    exact hfg _

/-- A levelwise discrete simplicial space satisfying the strict Segal condition is a Segal
space: its Segal maps are homeomorphisms. -/
theorem segal_of_discrete (Z : SimplicialObject TopCat.{0})
    [∀ m : ℕ, DiscreteTopology (Z _⦋m⦌)]
    (hinj : ∀ (n : ℕ) (s s' : Z _⦋n + 1⦌),
      (∀ i : Fin (n + 1), Z.map (mkOfSucc i).op s = Z.map (mkOfSucc i).op s') → s = s')
    (hsurj : ∀ (n : ℕ) (e : Fin (n + 1) → Z _⦋1⦌),
      (∀ i : Fin n, Z.δ 0 (e i.castSucc) = Z.δ 1 (e i.succ)) →
      ∃ s : Z _⦋n + 1⦌, ∀ i, Z.map (mkOfSucc i).op s = e i) :
    Z.IsSegalSpace := by
  intro n
  have hconst : ∀ (γ : C(I, Z _⦋0⦌)) (t : I), γ t = γ 0 := fun γ t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
  have hbij : Function.Bijective (Z.homotopySegalMap n) := by
    constructor
    · intro s s' h
      apply hinj n
      intro i
      have := congrArg (fun e => e.1.1 i) h
      exact this
    · rintro ⟨⟨e, γ⟩, h⟩
      obtain ⟨s, hs⟩ := hsurj n e (fun i => by rw [← (h i).1, ← (h i).2, hconst (γ i) 1])
      refine ⟨s, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · funext i
        exact hs i
      · funext i
        ext t
        show Z.δ 0 (Z.map (mkOfSucc i.castSucc).op s) = γ i t
        rw [hs, ← (h i).1, hconst (γ i) t]
  have hdisc : DiscreteTopology {e : (Fin (n + 1) → Z _⦋1⦌) × (Fin n → C(I, Z _⦋0⦌)) //
      ∀ i : Fin n, e.2 i 0 = Z.δ 0 (e.1 i.castSucc) ∧ e.2 i 1 = Z.δ 1 (e.1 i.succ)} := by
    refine DiscreteTopology.of_continuous_injective (f := fun e => e.1.1) ?_ ?_
    · exact continuous_fst.comp continuous_subtype_val
    · rintro ⟨⟨e, γ⟩, h⟩ ⟨⟨e', γ'⟩, h'⟩ (heq : e = e')
      subst heq
      have hγ : γ = γ' := by
        funext i
        ext t
        rw [hconst (γ i) t, hconst (γ' i) t]
        exact ((h i).1).trans ((h' i).1).symm
      subst hγ
      rfl
  have hiso : IsIso (TopCat.ofHom (Z.homotopySegalMap n)) := by
    refine ⟨TopCat.ofHom ⟨(Equiv.ofBijective _ hbij).symm, continuous_of_discreteTopology⟩,
      ?_, ?_⟩
    · exact ConcreteCategory.hom_ext _ _ fun x => (Equiv.ofBijective _ hbij).symm_apply_apply x
    · exact ConcreteCategory.hom_ext _ _ fun x => (Equiv.ofBijective _ hbij).apply_symm_apply x
  exact weq_of_isIso _

/-- The strict Segal condition for a simplicial set. -/
def StrictSegal (A : SimplexCategoryᵒᵖ ⥤ Type) : Prop :=
  (∀ (n : ℕ) (s s' : A.obj (op ⦋n + 1⦌)),
      (∀ i : Fin (n + 1), A.map (mkOfSucc i).op s = A.map (mkOfSucc i).op s') → s = s') ∧
  (∀ (n : ℕ) (e : Fin (n + 1) → A.obj (op ⦋1⦌)),
      (∀ i : Fin n, A.map (SimplexCategory.δ 0).op (e i.castSucc) =
        A.map (SimplexCategory.δ 1).op (e i.succ)) →
      ∃ s : A.obj (op ⦋n + 1⦌), ∀ i, A.map (mkOfSucc i).op s = e i)

theorem segal_of_strict (A : SimplexCategoryᵒᵖ ⥤ Type) (hA : StrictSegal A) :
    SimplicialObject.IsSegalSpace (A ⋙ disc ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  have : ∀ m : ℕ, DiscreteTopology
      ((A ⋙ disc ⋙ DeltaGenerated.deltaGeneratedToTop) _⦋m⦌) := fun m => ⟨rfl⟩
  exact segal_of_discrete _ hA.1 hA.2

/-- A simplicial set all of whose structure maps are bijective is strict Segal. -/
theorem strictSegal_of_bijective (A : SimplexCategoryᵒᵖ ⥤ Type)
    (hA : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b), Function.Bijective (A.map f)) :
    StrictSegal A := by
  constructor
  · intro n s s' h
    exact (hA (mkOfSucc (0 : Fin (n + 1))).op).1 (h 0)
  · intro n e he
    obtain ⟨s, hs⟩ := (hA (mkOfSucc (0 : Fin (n + 1))).op).2 (e 0)
    refine ⟨s, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero => exact hs
    | succ i ih =>
      apply (hA (SimplexCategory.δ 1).op).1
      rw [← he i, ← ih]
      have h1 : A.map (mkOfSucc i.succ).op ≫ A.map (SimplexCategory.δ 1).op =
          A.map (mkOfSucc i.castSucc).op ≫ A.map (SimplexCategory.δ 0).op := by
        rw [← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp,
          SimplexCategory.δ_zero_mkOfSucc, SimplexCategory.δ_one_mkOfSucc, Fin.succ_castSucc]
      exact congrArg (fun g => g s) h1

/-- The codiscrete nerve of `Bool`: `⦋m⦌ ↦ Bool^(m+1)`. -/
def cosk : SimplexCategoryᵒᵖ ⥤ Type where
  obj m := Fin (m.unop.len + 1) → Bool
  map {m m'} f := ↾(fun x => x ∘ f.unop.toOrderHom)
  map_id k := by ext x; rfl
  map_comp f g := by ext x; rfl

theorem strictSegal_cosk : StrictSegal cosk := by
  constructor
  · intro n s s' h
    funext j
    induction j using Fin.cases with
    | zero => exact congrFun (h 0) 0
    | succ i => exact congrFun (h i) 1
  · intro n e he
    refine ⟨(Fin.cases (e 0 0) (fun i => e i 1) : Fin (n + 2) → Bool), ?_⟩
    intro i
    funext j
    have hj : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hj j with rfl | rfl
    · induction i using Fin.cases with
      | zero => rfl
      | succ i' =>
        have := congrFun (he i') 0
        exact this
    · rfl

theorem segal_X (p : Fin 2) (k : II) : SimplicialObject.IsSegalSpace
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ Disc.obj SS ⋙
      DeltaGenerated.deltaGeneratedToTop) := by
  fin_cases p
  · refine segal_of_strict (Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 _ else
      (Functor.const _).obj (k j)) ⋙ SS) (strictSegal_of_bijective _ ?_)
    intro a b f
    exact Function.bijective_id
  · exact segal_of_strict cosk strictSegal_cosk

theorem segal_R (p : Fin 2) (k : II) : SimplicialObject.IsSegalSpace
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ Disc.obj RR ⋙
      DeltaGenerated.deltaGeneratedToTop) := by
  refine segal_of_strict (Functor.pi' (fun j : Fin 2 => if j = p then 𝟭 _ else
    (Functor.const _).obj (k j)) ⋙ RR) (strictSegal_of_bijective _ ?_)
  intro a b f
  exact Function.bijective_id

theorem essConst_R (p : Fin 2) (k : II) : ∀ l, DeltaGenerated.weakHomotopyEquivalences
    ((Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
      (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) ⋙
        Disc.obj RR).map (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) := by
  intro k'
  have : IsIso (disc.map (𝟙 Bool)) := inferInstance
  exact weq_of_isIso (disc.map (𝟙 Bool))

/-- The counit is not invertible in the localization: on path components in bidegree `(1,1)` it
is the diagonal `Bool → Bool × Bool`, which is not surjective. -/
theorem not_iso :
    ¬ IsIso ((NFoldSimplicialObject.levelwiseWeakEquivalences 2).Q.map (Disc.map iota)) := by
  apply not_isIso_of_lift _ Pi0 Pi0_inverts
  intro h
  have h1 : IsIso ((Pi0.map (Disc.map iota)).app (fun _ => op ⦋1⦌)) := inferInstance
  have h2 : IsIso (pi0.map (disc.map (iota.app (fun _ => op ⦋1⦌)))) := h1
  rw [isIso_iff_bijective] at h2
  obtain ⟨z, hz⟩ := h2.2 (ZerothHomotopy.mk (fun j : Fin 2 => decide (j = 0)))
  induction z using ZerothHomotopy.rec with | _ b =>
  have h3 := congrArg (eps0.app (SS.obj (fun _ => op ⦋1⦌))) hz
  have h4 : (fun _ : Fin 2 => b) = (fun j : Fin 2 => decide (j = 0)) := h3
  have h5 : b = decide ((0 : Fin 2) = 0) := congrFun h4 0
  have h6 : b = decide ((1 : Fin 2) = 0) := congrFun h4 1
  have h7 : decide ((0 : Fin 2) = 0) = decide ((1 : Fin 2) = 0) := h5.symm.trans h6
  exact absurd h7 (by decide)

end GivenExampleSol

theorem GivenExample.solution : GivenExample.target := by
  refine ⟨2, GivenExampleSol.Disc.obj GivenExampleSol.SS, le_refl 2,
    ⟨GivenExampleSol.Disc.obj GivenExampleSol.RR, ⟨GivenExampleSol.segal_R, GivenExampleSol.essConst_R⟩,
      GivenExampleSol.Disc.map GivenExampleSol.iota, ?_⟩, GivenExampleSol.segal_X, GivenExampleSol.not_iso⟩
  intro Y hY
  exact GivenExampleSol.bij_of_adj _ GivenExampleSol.Pi0 GivenExampleSol.Disc GivenExampleSol.Pi0_inverts GivenExampleSol.eta
    GivenExampleSol.eps GivenExampleSol.tri GivenExampleSol.iota Y
    (GivenExampleSol.key_bij (GivenExampleSol.Pi0.obj Y) (GivenExampleSol.H_of_segal Y hY))

/-- The witness for `SegalCoreflection` extracted from the existential statement
`GivenExample.solution` above, via `Exists.choose`. -/
noncomputable def example_SegalCoreflection :=
  Exists.choose (And.right (Exists.choose_spec (Exists.choose_spec (GivenExample.solution))))

end Given_bb9d3ebd

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SimplexCategory
open unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

namespace HybridSanity

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- In a discrete space every path is constant. -/
theorem eq_of_joined_of_discrete {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (a b : Y)
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have := PreconnectedSpace.constant (Y := Y) (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  simpa using this

/-- An isomorphism of Delta-generated spaces is a bijection of points. -/
theorem bijective_of_isIso {A B : DeltaGenerated.{0}} (f : A ⟶ B) [IsIso f] :
    Function.Bijective f.hom.hom := by
  refine Function.bijective_iff_has_inverse.2 ⟨(inv f).hom.hom, fun a => ?_, fun b => ?_⟩
  · exact congrArg (fun g : A ⟶ A => g.hom.hom a) (IsIso.hom_inv_id f)
  · exact congrArg (fun g : B ⟶ B => g.hom.hom b) (IsIso.inv_hom_id f)

/-- For `n = 1` every slice functor is the identity coordinate. -/
theorem pi'_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) :
      SimplexCategoryᵒᵖ ⥤ (Fin 1 → SimplexCategoryᵒᵖ)) = Functor.pi' (fun _ => 𝟭 _) := by
  congr 1
  funext j
  rw [if_pos (Subsingleton.elim j p)]

/-- For `n = 1` the glob slice is constant at `[0]`. -/
theorem pi'_glob_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
      (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) :
      (Fin 1 → SimplexCategoryᵒᵖ) ⥤ (Fin 1 → SimplexCategoryᵒᵖ)) =
    Functor.pi' (fun _ => (Functor.const _).obj (op ⦋0⦌)) := by
  congr 1
  funext j
  rw [if_neg (by rw [Subsingleton.elim j p]; exact lt_irrefl p), if_pos (Subsingleton.elim j p)]

/-- For `n = 1`, `X_{0}` as a constant 1-fold simplicial space. -/
theorem globSlice_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ)
    (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    globSlice p k X = Functor.pi' (fun _ => (Functor.const _).obj (op ⦋0⦌)) ⋙ X :=
  congrArg (fun F => F ⋙ X) (pi'_glob_one p k)

/-- For `n = 1` the globularity condition holds (the 0-fold space `X_0`). -/
theorem glob_one (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) (p : Fin 1)
    (k : Fin 1 → SimplexCategoryᵒᵖ) : ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((globSlice p k X).map (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) := by
  rw [globSlice_one]
  intro k'
  show DeltaGenerated.weakHomotopyEquivalences (X.map (𝟙 (fun _ => op ⦋0⦌)))
  rw [X.map_id]
  exact weq_id _

/-- For `n = 1` a 1-fold Segal space is a Segal space. -/
theorem isSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    IsSegalSpace X ↔ SimplicialObject.IsSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  unfold IsSegalSpace
  simp only [pi'_one]
  exact ⟨fun h => h.1 0 (fun _ => op ⦋0⦌), fun h => ⟨fun _ _ => h, glob_one X⟩⟩

/-- `ℝ¹` is a Delta-generated space (a test space). -/
instance : DeltaGeneratedSpace (Fin 1 → ℝ) :=
  inferInstanceAs (Topology.IsGeneratedBy (fun n : ℕ => Fin n → ℝ) ((fun n : ℕ => Fin n → ℝ) 1))

/-- The real line `ℝ¹`. -/
abbrev line : DeltaGenerated.{0} := DeltaGenerated.of (Fin 1 → ℝ)

/-- The line is not discrete. -/
theorem not_discreteTopology_line : ¬ DiscreteTopology line := by
  intro h
  have key := PreconnectedSpace.constant (Y := line) (α := I) inferInstance
    (f := fun t : I => (fun _ => (t : ℝ) : Fin 1 → ℝ))
    (continuous_pi fun _ => continuous_subtype_val) (x := 0) (y := 1)
  have := congrFun key 0
  simp at this

/-- Agreement: every n-fold Segal space is an n-uple Segal space. -/
theorem isNUpleSegalSpace_of_isSegalSpace {n : ℕ} {X : NFoldSimplicialObject n DeltaGenerated.{0}}
    (h : IsSegalSpace X) : IsNUpleSegalSpace X := by
  unfold IsSegalSpace at h
  exact h.1

/-- Agreement: for `n = 1`, n-uple and n-fold Segal spaces coincide (both are Segal spaces). -/
theorem isNUpleSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    IsNUpleSegalSpace X ↔ IsSegalSpace X := by
  unfold IsSegalSpace
  exact ⟨fun h => ⟨h, glob_one X⟩, fun h => h.1⟩

/-- Degenerate: every 0-fold simplicial space (a space) is a 0-uple Segal space. -/
theorem isNUpleSegalSpace_zero (X : NFoldSimplicialObject 0 DeltaGenerated.{0}) :
    IsNUpleSegalSpace X :=
  fun p => p.elim0

/-- Agreement: a complete n-fold Segal space is an n-fold Segal space satisfying every (CSS_i). -/
theorem isCompleteSegalSpace_iff_satisfiesCSS {n : ℕ}
    (X : NFoldSimplicialObject n DeltaGenerated.{0}) :
    IsCompleteSegalSpace X ↔ IsSegalSpace X ∧ ∀ p, SatisfiesCSS p X := by
  unfold IsCompleteSegalSpace SatisfiesCSS SimplicialObject.IsCompleteSegalSpace IsSegalSpace
  constructor
  · rintro ⟨hS, hC⟩
    exact ⟨hS, fun p k => ⟨hS.1 p (fun j => if j < p then k j else op ⦋0⦌), hC p k⟩⟩
  · rintro ⟨hS, hC⟩
    exact ⟨hS, fun p k => (hC p k).2⟩

/-- Characterisation: (SC_j) implies the globularity condition on `X_{k_1,…,k_{j-1},0,•,…,•}`
(a discrete constant simplicial space is essentially constant). -/
theorem weq_degeneracy_globSlice_of_satisfiesSC {n : ℕ} {p : Fin n}
    {X : NFoldSimplicialObject n DeltaGenerated.{0}} (h : SatisfiesSC p X)
    (k : Fin n → SimplexCategoryᵒᵖ) : ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((globSlice p k X).map (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) := by
  intro k'
  obtain ⟨hiso, hdisc⟩ := h k
  have := hdisc k'
  have := hiso (fun j => (const (k' j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ k')
  exact weq_of_bijective _ (fun a b hab => eq_of_joined_of_discrete a b hab) (bijective_of_isIso _)

/-- Agreement: for `n = 1`, (SC_1) says exactly that the space `X_0` is discrete. -/
theorem satisfiesSC_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    SatisfiesSC 0 X ↔ DiscreteTopology (X.obj fun _ => op ⦋0⦌) := by
  constructor
  · intro h
    have := (h (fun _ => op ⦋0⦌)).2 (fun _ => op ⦋0⦌)
    rw [globSlice_one] at this
    exact this
  · intro h k
    rw [globSlice_one]
    refine ⟨fun a b φ => ?_, fun _ => h⟩
    show IsIso (X.map (𝟙 (fun _ => op ⦋0⦌)))
    rw [X.map_id]
    infer_instance

/-- Non-instance: the constant n-fold space at the line fails (SC_1) (its objects form a
non-discrete space). -/
theorem not_satisfiesSC_const_line (n : ℕ) :
    ¬ SatisfiesSC 0
      ((Functor.const _).obj line : NFoldSimplicialObject (n + 1) DeltaGenerated.{0}) :=
  fun h => not_discreteTopology_line ((h fun _ => op ⦋0⦌).2 fun _ => op ⦋0⦌)

/-- Agreement: the 0-hybrid n-fold Segal spaces are the complete n-fold Segal spaces. -/
theorem isHybrid_zero_iff {n : ℕ} (X : NFoldSimplicialObject n DeltaGenerated.{0}) :
    IsHybrid 0 X ↔ IsCompleteSegalSpace X := by
  rw [isCompleteSegalSpace_iff_satisfiesCSS]
  unfold IsHybrid
  constructor
  · rintro ⟨hS, hC, -⟩
    exact ⟨hS, fun p => hC p (Nat.zero_le _)⟩
  · rintro ⟨hS, hC⟩
    exact ⟨hS, fun p _ => hC p, fun p hp => absurd hp (Nat.not_lt_zero _)⟩

/-- Agreement: the n-hybrid n-fold Segal spaces are the Segal n-categories. -/
theorem isHybrid_self_iff {n : ℕ} (X : NFoldSimplicialObject n DeltaGenerated.{0}) :
    IsHybrid n X ↔ IsSegalNCategory X := by
  unfold IsHybrid IsSegalNCategory
  constructor
  · rintro ⟨hS, -, hSC⟩
    exact ⟨hS, fun p => hSC p p.isLt⟩
  · rintro ⟨hS, hSC⟩
    exact ⟨hS, fun p hp => absurd p.isLt (not_lt.2 hp), fun p _ => hSC p⟩

/-- Non-instance: the constant space at the line is not 1-hybrid (its objects are not discrete). -/
theorem not_isHybrid_one_const_line (n : ℕ) :
    ¬ IsHybrid 1 ((Functor.const _).obj line : NFoldSimplicialObject (n + 1) DeltaGenerated.{0}) :=
  fun h => not_satisfiesSC_const_line n (h.2.2 0 (by simp))

/-- Test (Segal 1-categories): a 1-fold simplicial space is a Segal 1-category iff it is a
Segal space with a discrete space of objects. -/
theorem isSegalNCategory_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    IsSegalNCategory X ↔ SimplicialObject.IsSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) ∧
      DiscreteTopology (X.obj fun _ => op ⦋0⦌) := by
  unfold IsSegalNCategory
  rw [isSegalSpace_one_iff, ← satisfiesSC_one_iff]
  constructor
  · rintro ⟨hS, hSC⟩
    exact ⟨hS, hSC 0⟩
  · rintro ⟨hS, hSC⟩
    refine ⟨hS, fun p => ?_⟩
    rw [Fin.fin_one_eq_zero p]
    exact hSC

/-- Non-instance: the constant n-fold space at the line is not a Segal n-category. -/
theorem not_isSegalNCategory_const_line (n : ℕ) :
    ¬ IsSegalNCategory
      ((Functor.const _).obj line : NFoldSimplicialObject (n + 1) DeltaGenerated.{0}) :=
  fun h => not_satisfiesSC_const_line n (h.2 0)

/-- Degenerate: an n-fold Segal space is its own maximal n-fold Segal space (`R L ≃ id`). -/
theorem nonempty_segalCoreflection_self {n : ℕ} (X : NFoldSimplicialObject n DeltaGenerated.{0})
    (hX : IsSegalSpace X) : Nonempty (SegalCoreflection X) := by
  refine ⟨⟨X, hX, 𝟙 X, fun Y _ => ?_⟩⟩
  have : (fun g : (levelwiseWeakEquivalences n).Q.obj Y ⟶ (levelwiseWeakEquivalences n).Q.obj X =>
      g ≫ (levelwiseWeakEquivalences n).Q.map (𝟙 X)) = id :=
    funext fun g =>
      (congrArg (g ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id g)
  rw [this]
  exact Function.bijective_id

/-- Characterisation: for an n-fold Segal space `X` the counit `R(X) → X` is an isomorphism in
`Ho` (the unit of `L ⊣ R` is invertible, `L` is fully faithful). -/
theorem isIso_map_of_isSegalSpace {n : ℕ} {X : NFoldSimplicialObject n DeltaGenerated.{0}}
    (c : SegalCoreflection X) (hX : IsSegalSpace X) :
    IsIso ((levelwiseWeakEquivalences n).Q.map c.map) := by
  obtain ⟨g, hg⟩ := (c.bijective X hX).2 (𝟙 _)
  have hg' : g ≫ (levelwiseWeakEquivalences n).Q.map c.map = 𝟙 _ := hg
  refine ⟨⟨g, (c.bijective c.obj c.isSegalSpace).1 ?_, hg'⟩⟩
  show (_ ≫ g) ≫ _ = 𝟙 _ ≫ _
  rw [Category.assoc, hg', Category.comp_id, Category.id_comp]

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex (every horn in it is vacuous). -/
theorem kanComplex_emptySSet : SSet.KanComplex emptySSet := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ := exists_ne i
  exact PEmpty.elim (SSet.yonedaEquiv (f j hj))

/-- A simplicial set with no vertex maps to every simplicial set. -/
def toOfIsEmpty (K : SSet.{0}) (hK : IsEmpty (K _⦋0⦌)) (Y : SSet.{0}) : K ⟶ Y where
  app n := ↾fun x => (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
  naturality n m θ := by
    ext x
    exact (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim

/-- Two maps out of a simplicial set with no vertex are equal. -/
theorem hom_ext_of_isEmpty {K Y : SSet.{0}} (hK : IsEmpty (K _⦋0⦌)) (f g : K ⟶ Y) : f = g := by
  ext n x
  exact (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim

/-- A weak equivalence out of a simplicial set with no vertex has no vertex in its target
(extend the map to the empty Kan complex). -/
theorem isEmpty_of_weakEquivalences {A B : SSet.{0}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    (hA : IsEmpty (A _⦋0⦌)) : IsEmpty (B _⦋0⦌) := by
  obtain ⟨h, _⟩ := (hf _ kanComplex_emptySSet).1 (toOfIsEmpty A hA emptySSet)
  exact ⟨fun b => PEmpty.elim (h.app _ b)⟩

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem sSet_weakEquivalences_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · have H' : SSet.Homotopy (inv f ≫ f ≫ h) (inv f ≫ f ≫ h') :=
      { h := inv f ▷ Δ[1] ≫ H.h
        h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }
    simpa only [IsIso.inv_hom_id_assoc] using (⟨H'⟩ : Nonempty _)

/-- A `0`-simplex of `Map(A, Z)` is a map `A ⟶ Z`. -/
noncomputable def homOfMappingSpaceVertex {J : Type} [SmallCategory J] {A Z : J ⥤ SSet.{0}}
    (m : (SimplicialPresheaf.mappingSpace A Z) _⦋0⦌) : A ⟶ Z :=
  (Enriched.FunctorCategory.homEquiv SSet.{0}).symm ((SSet.unitHomEquiv _).symm m)

/-- A map `A ⟶ Z` is a `0`-simplex of `Map(A, Z)`. -/
noncomputable def mappingSpaceVertexOfHom {J : Type} [SmallCategory J] {A Z : J ⥤ SSet.{0}}
    (g : A ⟶ Z) : (SimplicialPresheaf.mappingSpace A Z) _⦋0⦌ :=
  SSet.unitHomEquiv _ (Enriched.FunctorCategory.homEquiv SSet.{0} g)

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory in
/-- `Map(f, Z)` is Mathlib's enriched precomposition `eHomWhiskerRight`. -/
theorem mappingSpacePrecomp_eq {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}} (f : A ⟶ B)
    (Z : J ⥤ SSet.{0}) :
    SimplicialPresheaf.mappingSpacePrecomp f Z = eHomWhiskerRight SSet.{0} f Z :=
  rfl

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory in
/-- `Map(f, Z)` is an isomorphism when `f` is. -/
theorem isIso_mappingSpacePrecomp {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}} (f : A ⟶ B)
    [IsIso f] (Z : J ⥤ SSet.{0}) : IsIso (SimplicialPresheaf.mappingSpacePrecomp f Z) := by
  refine ⟨⟨SimplicialPresheaf.mappingSpacePrecomp (inv f) Z, ?_, ?_⟩⟩ <;>
    rw [mappingSpacePrecomp_eq, mappingSpacePrecomp_eq, ← eHomWhiskerRight_comp] <;> simp <;> rfl

/-- The levelwise empty object of `sSpace_n`. -/
abbrev emptySpace (n : ℕ) : (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0} :=
  (Functor.const _).obj emptySSet

/-- The terminal object `∗` of `sSpace_n`. -/
abbrev pointSpace (n : ℕ) : (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0} :=
  (Functor.const _).obj Δ[0]

/-- The map `∅ → ∗` in `sSpace_n`. -/
def emptyToPoint (n : ℕ) : emptySpace n ⟶ pointSpace n :=
  (Functor.const _).map (toOfIsEmpty emptySSet ⟨fun x => PEmpty.elim x⟩ Δ[0])

/-- `∅` is injectively fibrant: a levelwise trivial cofibration `A → B` with `A` mapping
to `∅` has `A`, hence `B`, levelwise empty. -/
theorem injectiveFibrations_emptySpace (n : ℕ) :
    SimplicialPresheaf.injectiveFibrations _ (terminal.from (emptySpace n)) := by
  intro A B i hi
  refine ⟨fun {t _} _ => ?_⟩
  have hA : ∀ j, IsEmpty ((A.obj j) _⦋0⦌) := fun j => ⟨fun a => PEmpty.elim ((t.app j).app _ a)⟩
  have hB : ∀ j, IsEmpty ((B.obj j) _⦋0⦌) := fun j => isEmpty_of_weakEquivalences (hi.2 j) (hA j)
  let l : B ⟶ emptySpace n :=
    { app j := toOfIsEmpty _ (hB j) _
      naturality j _ _ := hom_ext_of_isEmpty (hB j) _ _ }
  exact ⟨⟨{ l := l
            fac_left := NatTrans.ext (funext fun j => hom_ext_of_isEmpty (hA j) _ _)
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Agreement: isomorphisms of `sSpace_n` are weak equivalences of every `sSpace^P_{n,∗}`
(`Map(f, Z)` is an isomorphism). -/
theorem segalModelStructure_weakEquivalences_of_isIso {n : ℕ}
    (cof : MorphismProperty ((Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}))
    (P : ObjectProperty (NFoldSimplicialObject n DeltaGenerated.{0}))
    {A B : (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}} (f : A ⟶ B) [IsIso f] :
    (segalModelStructure cof P).weakEquivalences f :=
  fun Z _ _ =>
    have := isIso_mappingSpacePrecomp f Z
    sSet_weakEquivalences_of_isIso _

/-- Non-instance: when every object is local, `∅ → ∗` is not a local weak equivalence: against the
injectively fibrant `∅` it gives `Map(∗, ∅) = ∅ → Map(∅, ∅) = ∗`. -/
theorem not_segalLocalWeakEquivalences_top_emptyToPoint (n : ℕ) :
    ¬ segalLocalWeakEquivalences (fun _ => True) (emptyToPoint n) := by
  intro h
  have h0 : IsEmpty ((SimplicialPresheaf.mappingSpace (pointSpace n) (emptySpace n)) _⦋0⦌) :=
    ⟨fun m => PEmpty.elim (((homOfMappingSpaceVertex m).app fun _ => op ⦋0⦌).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 Δ[0])))⟩
  exact (isEmpty_of_weakEquivalences (h _ (injectiveFibrations_emptySpace n) trivial) h0).false
    (mappingSpaceVertexOfHom (𝟙 _))

/-- Degenerate: with no local objects every map is a weak equivalence. -/
theorem segalLocalWeakEquivalences_bot {n : ℕ} {A B : (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}}
    (f : A ⟶ B) : segalLocalWeakEquivalences (fun _ => False) f :=
  fun _ _ h => h.elim

/-- Degenerate: with no local objects the fibrations are the maps lifting against all
cofibrations (the trivial cofibrations are the cofibrations). -/
theorem segalModelStructure_fibrations_bot {n : ℕ}
    (cof : MorphismProperty ((Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0})) :
    (segalModelStructure cof (fun _ => False)).fibrations = cof.rlp := by
  show (cof ⊓ segalLocalWeakEquivalences _).rlp = cof.rlp
  congr 1
  ext A B f
  exact ⟨fun h => h.1, fun h => ⟨h, segalLocalWeakEquivalences_bot f⟩⟩

/-- Agreement: at `n = 1` the identity of the point `∗` is a cofibration of each of the six
structures `sSpace^{(C)Se}_{1,∗}` (the schema at `cof = ⊥` has no cofibration at all). -/
theorem sSpace_one_cofibrations_id_point (s : SSpaceLocal) (t : SSpaceCof) :
    (sSpace 1 s t).cofibrations (𝟙 ((Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj Δ[0])) := by
  cases t
  · exact fun j => (inferInstance : Mono (𝟙 Δ[0]))
  · exact fun _ _ _ _ => HasLiftingProperty.of_left_iso _ _

/-- Characterisation: the cofibrations of `sSpace^{(C)Se}_{n,c}` are the levelwise monomorphisms
(the injective, i.e. Reedy, cofibrations). -/
theorem sSpace_c_cofibrations_iff {n : ℕ} (s : SSpaceLocal)
    {A B : (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0}} (f : A ⟶ B) :
    (sSpace n s .c).cofibrations f ↔ ∀ j, Mono (f.app j) :=
  Iff.rfl

/-- Agreement: localising further at essential constancy adds weak equivalences: every weak
equivalence of `sSpace^{Se}_{n,∗}` (n-uple) is one of `sSpace^{Se}_{n,∗}` (n-fold). -/
theorem sSpace_weakEquivalences_seUple_le_se {n : ℕ} (t t' : SSpaceCof) :
    (sSpace n .seUple t).weakEquivalences ≤ (sSpace n .se t').weakEquivalences :=
  fun _ _ _ h Z hZ hP => h Z hZ (isNUpleSegalSpace_of_isSegalSpace hP)

/-- Agreement: localising further at completeness adds weak equivalences: every weak equivalence
of `sSpace^{Se}_{n,∗}` (n-fold) is one of `sSpace^{CSe}_{n,∗}`. -/
theorem sSpace_weakEquivalences_se_le_cse {n : ℕ} (t t' : SSpaceCof) :
    (sSpace n .se t).weakEquivalences ≤ (sSpace n .cse t').weakEquivalences :=
  fun _ _ _ h Z hZ hP => h Z hZ ((isCompleteSegalSpace_iff_satisfiesCSS _).1 hP).1

universe u

section HybridCompletion

variable {m r : ℕ}

/-- Reindexing the last indices of a space is reindexing the space, the first indices
being constant. -/
theorem comp_lastIndices {A : Type} [Category A] (k : Fin m → SimplexCategoryᵒᵖ)
    (G : Fin r → A ⥤ SimplexCategoryᵒᵖ) (X : NFoldSimplicialObject (m + r) DeltaGenerated.{u})
    (G' : Fin (m + r) → A ⥤ SimplexCategoryᵒᵖ)
    (hl : ∀ i, G' (Fin.castAdd r i) = (Functor.const _).obj (k i))
    (hr : ∀ i, G' (Fin.natAdd m i) = G i) :
    Functor.pi' G ⋙ lastIndices k X = Functor.pi' G' ⋙ X := by
  show Functor.pi' (fun j => Functor.pi' G ⋙ _) ⋙ X = _
  congr 2
  funext j
  induction j using Fin.addCases with
  | left i => rw [Fin.addCases_left, hl]; rfl
  | right i => rw [Fin.addCases_right, hr]; rfl

/-- The last indices of an m-hybrid space form a complete Segal space. -/
theorem isCompleteSegalSpace_lastIndices {X : NFoldSimplicialObject (m + r) DeltaGenerated.{u}}
    (hX : IsHybrid m X) (k : Fin m → SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (lastIndices k X) := by
  obtain ⟨⟨hS, hG⟩, hC, -⟩ := hX
  refine ⟨⟨fun p l => ?_, fun p l l' => ?_⟩, fun p l => ?_⟩
  · have := hS (Fin.natAdd m p) (Fin.addCases k l)
    rw [← Functor.assoc, comp_lastIndices k _ X
      (fun j => if j = Fin.natAdd m p then 𝟭 _ else (Functor.const _).obj (Fin.addCases k l j))
      (fun i => ?_) (fun i => ?_), Functor.assoc]
    · exact this
    · rw [if_neg, Fin.addCases_left]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · simp only [Fin.natAdd_inj, Fin.addCases_right]
  · let F := globSlice (Fin.natAdd m p) (Fin.addCases k l) X
    let E : (Fin r → SimplexCategoryᵒᵖ) ⥤ (Fin (m + r) → SimplexCategoryᵒᵖ) :=
      Functor.pi' (fun j => Fin.addCases (fun _ => (Functor.const _).obj (op ⦋0⦌))
        (fun i => Pi.eval (fun _ => SimplexCategoryᵒᵖ) i) j)
    have e : globSlice p l (lastIndices k X) = E ⋙ F := by
      rw [globSlice, comp_lastIndices k _ X (fun j => E ⋙ if j < Fin.natAdd m p then
        (Functor.const _).obj (Fin.addCases k l j) else if j = Fin.natAdd m p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)
        (fun i => ?_) (fun i => ?_)]
      · rfl
      · rw [if_pos (Fin.lt_def.2 (by simp; omega)), Fin.addCases_left]
        rfl
      · simp only [Fin.natAdd_lt_natAdd_iff, Fin.natAdd_inj, Fin.addCases_right]
        split_ifs
        · rfl
        · rfl
        · simp only [E]
          exact (Functor.pi'_eval _ _).trans (Fin.addCases_right i)
    have hF : ∀ {a b : Fin (m + r) → SimplexCategoryᵒᵖ} (_ : a = fun _ => op ⦋0⦌) (f : a ⟶ b),
        DeltaGenerated.weakHomotopyEquivalences (F.map f) := by
      rintro a b rfl f
      have : f = fun j => (const (b j).unop ⦋0⦌ 0).op :=
        funext fun j => Quiver.Hom.unop_inj (eq_const_to_zero _)
      rw [this]
      exact hG _ _ b
    have h0 : E.obj (fun _ => op ⦋0⦌) = fun _ => op ⦋0⦌ := by
      funext j
      induction j using Fin.addCases <;> simp [E]
    show DeltaGenerated.weakHomotopyEquivalences ((globSlice p l (lastIndices k X)).map _)
    rw [e]
    exact hF h0 _
  · have := (hC (Fin.natAdd m p) (by simp) (Fin.addCases k l)).2
    rw [← Functor.assoc, comp_lastIndices k _ X (fun j => if j = Fin.natAdd m p then 𝟭 _ else
      (Functor.const _).obj (if j < Fin.natAdd m p then Fin.addCases k l j else op ⦋0⦌))
      (fun i => ?_) (fun i => ?_), Functor.assoc]
    · exact this
    · rw [if_neg, if_pos (Fin.lt_def.2 (by simp; omega)), Fin.addCases_left]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · simp only [Fin.natAdd_inj, Fin.natAdd_lt_natAdd_iff, Fin.addCases_right]

/-- An m-hybrid n-fold Segal space is its own m-hybrid completion, with the identity. -/
def hybridCompletionSelf (X : NFoldSimplicialObject (m + r) DeltaGenerated.{u})
    (hX : IsHybrid m X) : HybridCompletion m X :=
  ⟨X, hX, 𝟙 X, fun k D => by
    rw [Functor.whiskerLeft_id', CategoryTheory.Functor.map_id]
    exact ⟨fun g g' h => by simpa using h, fun g => ⟨g, Category.id_comp g⟩⟩⟩

/-- For each value of the first `m` indices an m-hybrid completion is a completion in the last
indices; for `m = 0` this is the completion of the whole space. -/
def completionLastIndices {X : NFoldSimplicialObject (m + r) DeltaGenerated.{u}}
    (c : HybridCompletion m X) (k : Fin m → SimplexCategoryᵒᵖ) :
    Completion (lastIndices k X) :=
  ⟨⟨lastIndices k c.obj, isCompleteSegalSpace_lastIndices c.isHybrid k⟩,
    Functor.whiskerLeft _ c.map, c.bijective k⟩

/-- With no index fixed, restricting to the last indices changes nothing. -/
theorem lastIndices_zero (X : NFoldSimplicialObject (0 + 1) DeltaGenerated.{u})
    (k : Fin 0 → SimplexCategoryᵒᵖ) : lastIndices k X = X := by
  show Functor.pi' _ ⋙ X = X
  conv_rhs => rw [← Functor.id_comp X]
  refine congrArg (· ⋙ X) ?_
  rw [show (𝟭 (Fin 1 → SimplexCategoryᵒᵖ)) = Functor.pi' (fun j => Pi.eval _ j) from rfl]
  congr 1
  funext j
  fin_cases j
  rfl

/-- The hybrid completion map of an m-hybrid space is invertible in `Ho` on the last indices. -/
theorem isIso_map_of_isHybrid : ∀ {m r : ℕ}
    {X : NFoldSimplicialObject (m + r) DeltaGenerated.{0}} (c : HybridCompletion m X),
    IsHybrid m X → ∀ k : Fin m → SimplexCategoryᵒᵖ,
      IsIso ((levelwiseWeakEquivalences r).Q.map (Functor.whiskerLeft
        (Functor.pi' fun j => Fin.addCases (fun i => (Functor.const _).obj (k i))
          (fun i => Pi.eval (fun _ => SimplexCategoryᵒᵖ) i) j) c.map)) := by
  intro m r X c hX k
  obtain ⟨g, hg⟩ := (c.bijective k ⟨_, isCompleteSegalSpace_lastIndices hX k⟩).2 (𝟙 _)
  refine ⟨⟨g, hg, (c.bijective k ⟨_, isCompleteSegalSpace_lastIndices c.isHybrid k⟩).1 ?_⟩⟩
  show _ ≫ g ≫ _ = _ ≫ 𝟙 _
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) hg).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Two m-hybrid completions agree in `Ho` at every value of the first `m` indices. -/
theorem hybridCompletion_unique {X : NFoldSimplicialObject (m + r) DeltaGenerated.{u}}
    (c c' : HybridCompletion m X) (k : Fin m → SimplexCategoryᵒᵖ) :
    ∃ e : (levelwiseWeakEquivalences r).Q.obj (lastIndices k c.obj) ≅
        (levelwiseWeakEquivalences r).Q.obj (lastIndices k c'.obj),
      (levelwiseWeakEquivalences r).Q.map (Functor.whiskerLeft _ c.map) ≫ e.hom =
        (levelwiseWeakEquivalences r).Q.map (Functor.whiskerLeft _ c'.map) :=
  Completion.exists_iso_map_comp (completionLastIndices c k) (completionLastIndices c' k)

/-- The discrete (∞,2)-category on two objects. -/
abbrev twoObjects : NFoldSimplicialObject (2 + 0) DeltaGenerated.{0} :=
  (Functor.const _).obj (Given_bb9d3ebd.GivenExampleSol.disc.obj Bool)

/-- The discrete (∞,2)-category on two objects is 2-hybrid. -/
theorem isHybrid_twoObjects : IsHybrid 2 twoObjects := by
  refine ⟨⟨Given_bb9d3ebd.GivenExampleSol.segal_R, Given_bb9d3ebd.GivenExampleSol.essConst_R⟩,
    fun p hp => absurd p.isLt (not_lt.2 hp),
    fun p _ k => ⟨fun a b φ => ?_, fun _ => ⟨rfl⟩⟩⟩
  show IsIso (𝟙 (Given_bb9d3ebd.GivenExampleSol.disc.obj Bool))
  infer_instance

/-- The 2-hybrid completion of the discrete (∞,2)-category on two objects is itself, by the
identity. -/
theorem hybridCompletion_twoObjects :
    ∃ c : HybridCompletion 2 twoObjects, c.obj = twoObjects ∧ HEq c.map (𝟙 twoObjects) :=
  ⟨hybridCompletionSelf _ isHybrid_twoObjects, rfl, HEq.rfl⟩

/-- The constant space at the line, whose objects are not discrete, is not its own 1-hybrid
completion: the completion changes it. -/
theorem hybridCompletion_line_ne (n : ℕ)
    (c : HybridCompletion 1
      ((Functor.const _).obj line : NFoldSimplicialObject (1 + n) DeltaGenerated.{0})) :
    c.obj ≠ (Functor.const _).obj line := fun e => by
  have h := (e ▸ c.isHybrid : IsHybrid 1
    ((Functor.const _).obj line : NFoldSimplicialObject (1 + n) DeltaGenerated.{0}))
  exact not_discreteTopology_line ((h.2.2 ⟨0, by omega⟩ Nat.zero_lt_one fun _ => op ⦋0⦌).2
    fun _ => op ⦋0⦌)

/-- A completion in all the indices (`m = 0`) of the discrete two-point space still has two
components, so the map to the point is none. -/
theorem components_hybridCompletion_bool
    (c : HybridCompletion 0 ((Functor.const _).obj (Given_bb9d3ebd.GivenExampleSol.disc.obj Bool) :
      NFoldSimplicialObject (0 + 0) DeltaGenerated.{0})) :
    Nonempty (ZerothHomotopy (Given_bb9d3ebd.GivenExampleSol.disc.obj Bool) ≃
      ZerothHomotopy (c.obj.obj fun i => i.elim0)) := by
  have := isIso_map_of_isHybrid c
    ⟨⟨fun p => p.elim0, fun p => p.elim0⟩, fun p => p.elim0, fun p => p.elim0⟩ fun i => i.elim0
  obtain ⟨ψ⟩ := DeltaGenerated.nonempty_zerothHomotopy_equiv_of_iso_Q
    (fun i : Fin 0 => i.elim0) (@asIso _ _ _ _ _ this)
  refine ⟨ψ.trans (Equiv.cast ?_)⟩
  exact congrArg (fun t => ZerothHomotopy (c.obj.obj t)) (funext fun i => i.elim0)

end HybridCompletion

/-- A discrete space stays discrete in Delta-generated spaces. -/
theorem discreteTopology_toDeltaGenerated_discrete (T : Type) :
    DiscreteTopology (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj T)) :=
  discreteTopology_iff_forall_isOpen.2 fun s => by
    rw [show s = (DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj T)).hom ⁻¹' s
      from rfl]
    exact (@isOpen_discrete (TopCat.discrete.obj T) _ ⟨rfl⟩ s).preimage
      (DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj T)).hom.continuous

/-- A discrete simplicial set in the first of two directions, `(a, b) ↦ A_a`. -/
abbrev firstDirection (A : SimplexCategoryᵒᵖ ⥤ Type) :
    NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ A ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The simplicial set `[b] ↦ N(ℤ/2)_b`, with one vertex and two edges. -/
abbrev twoEdges : SimplexCategoryᵒᵖ ⥤ Type := nerve (SingleObj (Multiplicative (ZMod 2)))

/-- `(a, b) ↦ N(ℤ/2)_b^(a+1)`: one point for `b = 0`, the indiscrete nerve on the two
edges for `b = 1`. -/
abbrev collapsed : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  { obj := fun t => Fin ((t 0).unop.len + 1) → twoEdges.obj (t 1)
    map := fun f => TypeCat.ofHom fun x i => twoEdges.map (f 1) (x ((f 0).unop.toOrderHom i))
    map_id := fun t => by ext x i; simp
    map_comp := fun f g => by ext x i; simp } ⋙
    TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The conditions (SC_j) fix the indices before the j-th: a space which varies only in the first
direction satisfies (SC_2). -/
theorem satisfiesSC_firstDirection :
    ∀ A : SimplexCategoryᵒᵖ ⥤ Type, SatisfiesSC 1 (firstDirection A) := by
  intro A k
  refine ⟨fun a b φ => ?_, fun a => discreteTopology_toDeltaGenerated_discrete _⟩
  show IsIso ((A ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated).map (𝟙 (k 0)))
  infer_instance

/-- The conditions (CSS_i) put the indices after the i-th at `0`: the space `collapsed` satisfies
(CSS_1), its slice there being a point in every degree. -/
theorem satisfiesCSS_collapsed : SatisfiesCSS 0 collapsed := by
  intro k
  have hQ : ∀ u v : twoEdges.obj (op ⦋0⦌), u = v := fun u v =>
    ComposableArrows.ext₀ (C := SingleObj (Multiplicative (ZMod 2))) rfl
  let Z : SimplicialObject TopCat.{0} := (Functor.pi' (fun j : Fin 2 => if j = 0 then 𝟭 _ else
    (Functor.const _).obj (if j < 0 then k j else op ⦋0⦌)) ⋙ collapsed ⋙
    DeltaGenerated.deltaGeneratedToTop)
  have hZ : ∀ (m : ℕ) (u v : Z _⦋m⦌), u = v := fun m u v => funext fun i => hQ _ _
  refine ⟨fun m => ?_, ⟨fun x => SimplicialObject.isInvertible_σ Z x, ?_⟩⟩
  · exact weq_of_bijective _ (fun a b _ => Subtype.ext (Prod.ext (funext fun _ => hZ _ _ _)
        (funext fun _ => ContinuousMap.ext fun _ => hZ _ _ _)))
      ⟨fun _ _ _ => hZ _ _ _, fun b => ⟨fun _ => ComposableArrows.mk₀ (SingleObj.star _),
        Subtype.ext (Prod.ext (funext fun _ => hZ _ _ _)
          (funext fun _ => ContinuousMap.ext fun _ => hZ _ _ _))⟩⟩
  · exact weq_of_bijective _ (fun a b _ => Subtype.ext (hZ _ _ _))
      ⟨fun _ _ _ => hZ _ _ _, fun b => ⟨fun _ => ComposableArrows.mk₀ (SingleObj.star _),
        Subtype.ext (hZ _ _ _)⟩⟩

/-- The object of a Segal coreflection of a 2-fold space is essentially constant at the first
index `0`: the degeneracy from its space of objects to its level `(0, 1)` is a weak equivalence. -/
theorem segalCoreflection_essentiallyConstant :
    ∀ {X : NFoldSimplicialObject 2 DeltaGenerated.{0}} (R : SegalCoreflection X),
      DeltaGenerated.weakHomotopyEquivalences ((globSlice 0 (fun _ => op ⦋0⦌) R.obj).map
        (fun _ => (const ⦋1⦌ ⦋0⦌ 0).op :
          (fun _ : Fin 2 => op ⦋0⦌) ⟶ fun _ : Fin 2 => op ⦋1⦌)) :=
  fun R => R.isSegalSpace.2 0 _ _

/-- The simplicial set `[k] ↦ T^(k+1)`, the nerve of the indiscrete category on `T`. -/
abbrev indiscrete (T : Type) : SimplexCategoryᵒᵖ ⥤ Type where
  obj m := Fin (m.unop.len + 1) → T
  map f := TypeCat.ofHom fun x => x ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The indiscrete nerve on two or more objects is not complete: its edges between two
objects are invertible and not degenerate. -/
theorem not_isComplete_indiscrete {T : Type} {a b : T} (h : a ≠ b) :
    ¬ SimplicialObject.IsComplete (indiscrete T ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated ⋙
      DeltaGenerated.deltaGeneratedToTop) := by
  rintro ⟨hσ, hw⟩
  let Z : SimplicialObject TopCat.{0} := indiscrete T ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated ⋙
      DeltaGenerated.deltaGeneratedToTop
  let f : Z _⦋1⦌ := (![a, b] : Fin 2 → T)
  let f' : Z _⦋1⦌ := (![b, a] : Fin 2 → T)
  let x : Z _⦋0⦌ := ((fun _ => a) : Fin 1 → T)
  let y : Z _⦋0⦌ := ((fun _ => b) : Fin 1 → T)
  have hd : ∀ (g : Fin 2 → T) (u v : T), g 0 = u → g 1 = v →
      (Z.δ 1 (g : Z _⦋1⦌), Z.δ 0 (g : Z _⦋1⦌)) =
        (((fun _ => u) : Fin 1 → T), ((fun _ => v) : Fin 1 → T)) := by
    intro g u v hu hv
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> rw [Fin.fin_one_eq_zero i]
    exacts [hu, hv]
  let c : ∀ (g : Z _⦋1⦌) {u v : Z _⦋0⦌}, (Z.δ 1 g, Z.δ 0 g) = (u, v) → Z.MappingClasses u v :=
    fun g _ _ hg => ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback
      ((Z.δ 1).hom.prodMk (Z.δ 0).hom) (ContinuousMap.const PUnit _) ⟨(g, PUnit.unit), hg⟩)
  have cl : ∀ (g g' : Z _⦋1⦌) {u v : Z _⦋0⦌} (hg : (Z.δ 1 g', Z.δ 0 g') = (u, v)),
      g = g' → Z.IsClassOf g (c g' hg) := by
    rintro g g' u v hg rfl
    exact ⟨hg, rfl⟩
  have hinv : Z.IsInvertible f := by
    refine ⟨x, y, c f (hd _ a b rfl rfl), c f' (hd _ b a rfl rfl),
      c (Z.σ 0 x) (hd (fun _ => a) a a rfl rfl), c (Z.σ 0 y) (hd (fun _ => b) b b rfl rfl),
      ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_⟩
    · refine Z.composes_of_faces ((![a, b, a] : Fin 3 → T) : Z _⦋2⦌) ?_ ?_ ?_
      · exact cl _ _ _ (funext fun i => by fin_cases i <;> rfl)
      · exact cl _ _ _ (funext fun i => by fin_cases i <;> rfl)
      · exact cl _ _ _ (funext fun i => by fin_cases i <;> rfl)
    · refine Z.composes_of_faces ((![b, a, b] : Fin 3 → T) : Z _⦋2⦌) ?_ ?_ ?_
      · exact cl _ _ _ (funext fun i => by fin_cases i <;> rfl)
      · exact cl _ _ _ (funext fun i => by fin_cases i <;> rfl)
      · exact cl _ _ _ (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨q, hq⟩ := hw.1.2 (ZerothHomotopy.mk (⟨f, hinv⟩ : Z.invertibles))
  induction q with | mk z => ?_
  have e : Z.σ 0 z = f := congrArg Subtype.val (TopCat.eq_of_joined_toDeltaGenerated
    (fun p p' hp => Subtype.ext (TopCat.eq_of_joined_toDeltaGenerated
      TopCat.eq_of_joined_discrete _ _ (hp.map continuous_subtype_val))) _ _ (Quotient.exact hq))
  exact h ((congrFun e 0).symm.trans (congrFun e 1))

/-- That nerve as a 1-fold simplicial space. -/
abbrev indiscreteOne : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ indiscrete Bool ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

/-- Non-instance: the indiscrete nerve on two objects, a Segal space, fails (CSS_1): it is not
complete. -/
theorem not_satisfiesCSS_indiscrete : ¬ SatisfiesCSS 0 indiscreteOne := by
  intro T
  have hc := (T fun _ => op ⦋0⦌).2
  rw [show (fun j : Fin 1 => if j = 0 then 𝟭 SimplexCategoryᵒᵖ else (Functor.const _).obj
    (if j < 0 then op ⦋0⦌ else op ⦋0⦌)) = fun _ => 𝟭 _ from
      funext fun j => if_pos (Subsingleton.elim j 0)] at hc
  exact not_isComplete_indiscrete Bool.false_ne_true hc

/-- The nerve of `[1]` in the first of two directions is 1-hybrid, with both kinds of condition in
force: its objects are discrete, and it is complete in the second direction. -/
theorem isHybrid_nerve_firstDirection :
    IsHybrid (n := 2) 1 (firstDirection NFoldSegalSanity.intervalSS) := by
  let A := NFoldSegalSanity.intervalSS
  have hW : ∀ c, DeltaGenerated.weakHomotopyEquivalences
      ((A ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated).map (𝟙 c)) := fun c => by
    rw [CategoryTheory.Functor.map_id]
    exact weq_id _
  have hc : ∀ c : SimplexCategoryᵒᵖ, SimplicialObject.IsCompleteSegalSpace
      ((Functor.const SimplexCategoryᵒᵖ).obj c ⋙ A ⋙ TopCat.discrete ⋙
        TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop) := by
    intro c
    have hj := fun (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj (A.obj c))) h =>
      TopCat.eq_of_joined_toDeltaGenerated TopCat.eq_of_joined_discrete a b h
    refine ⟨SimplicialObject.isSegalSpace_of_forall_joined_eq _ hj hj
      (fun n s t h => h 0) (fun n e he => ⟨e 0, fun i => ?_⟩),
      SimplicialObject.isComplete_of_forall_joined_eq hj fun f _ => ⟨f, rfl⟩⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (he i)
  refine ⟨⟨fun p k => ?_, fun p k l => ?_⟩, fun p hp k => ?_, fun p hp k => ?_⟩
  · fin_cases p
    · exact NFoldSegalSanity.isSegalSpace_nerveSS
    · exact (hc (k 0)).1
  · fin_cases p
    · exact hW (op ⦋0⦌)
    · exact hW (k 0)
  · fin_cases p
    · simp at hp
    · exact hc (k 0)
  · obtain rfl : p = 0 := Fin.ext (by simpa using hp)
    refine ⟨fun a b φ => ?_, fun a => discreteTopology_toDeltaGenerated_discrete _⟩
    show IsIso ((A ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated).map (𝟙 (op ⦋0⦌)))
    infer_instance

/-- That space is its own 1-hybrid completion, the last index being completed by the identity. -/
theorem hybridCompletion_nerve_firstDirection :
    ∃ c : HybridCompletion (r := 1) 1 (firstDirection NFoldSegalSanity.intervalSS),
      c.obj = firstDirection NFoldSegalSanity.intervalSS :=
  ⟨hybridCompletionSelf (m := 1) (r := 1) _ isHybrid_nerve_firstDirection, rfl⟩

/-- The nerve of `[1]` is its own completion in its one index (`m = 0`), by the identity. -/
theorem hybridCompletion_nerveOne :
    ∃ c : HybridCompletion (r := 1) 0 NFoldSegalSanity.nerveOne,
      c.obj = NFoldSegalSanity.nerveOne :=
  ⟨hybridCompletionSelf (m := 0) (r := 1) _ ((isHybrid_zero_iff _).2
    NFoldSegalSanity.nerveCat.property), rfl⟩

end HybridSanity

end

/-
A handle of index one behind a further component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.CellCarried
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleValues
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOver
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SwapLoops
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Standard.Front

/-!
# Handles behind a further component

A handle of index one with its cells gives, behind a further component, one with both cells
whiskered by that component: exchanges bring the standard handles to the front and diffeomorphisms
go behind point by point.  Its belt is the belt put behind, it stands on the components of the
feet put behind and it carries every loop of the further component to that loop.

## Main definitions

* `BordismPresentation.StandardPiece.behindMap`: the later components inside one component more.

## Main results

* `exists_behind_pair`, `exists_swap_pair`: the diffeomorphisms with both values.
* `apart_inHead_behindMap`: a loop of the first component and one behind it are apart.
* `standsOn_move_iff`: feet of a moved handle.
* `IsHandleValue.exists_behind`: the handle behind.
-/

open scoped Manifold ContDiff
open Set Function Topology CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.Surgery

variable {L M L' M' : ClosedOrientedManifold 2} {x : L ⟶ M}

/-- A handle moved by diffeomorphisms is a translate. -/
theorem comm_move (x : L ⟶ M) (f : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
    (hf : L'.orientation.Preserves L.orientation f) (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
    (hg : M.orientation.Preserves M'.orientation g) :
    x ≫ (Hom.ofDiffeo g hg : M ⟶ M') = (Hom.ofDiffeo f.symm (preserves_symm f hf) : L ⟶ L') ≫
      ((Hom.ofDiffeo f hf : L' ⟶ L) ≫ x ≫ (Hom.ofDiffeo g hg : M ⟶ M')) :=
  ((ClosedOrientedManifold.isoOfDiffeo f hf).inv_hom_id_assoc _).symm

variable (f : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hf : L'.orientation.Preserves L.orientation f)
  (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g)

/-- **The feet of a moved handle** are those moved back. -/
theorem standsOn_move_iff {γ : C(Circle, M.carrier)} {p : Bool → L'.carrier} :
    StandsOn ((Hom.ofDiffeo f hf : L' ⟶ L) ≫ x ≫ (Hom.ofDiffeo g hg : M ⟶ M'))
        ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp γ) p ↔
      StandsOn x γ (fun i => f (p i)) := by
  have key : ∀ z, Linked ((Hom.ofDiffeo f hf : L' ⟶ L) ≫ x ≫ (Hom.ofDiffeo g hg : M ⟶ M'))
      (f.symm z) (g (γ 1)) ↔ Linked x z (γ 1) :=
    fun z => linked_iff_of_comm (comm_move x f hf g hg) z (γ 1)
  refine ⟨fun h z => ((key z).symm.trans (h (f.symm z))).trans (exists_congr fun i => ?_),
    fun h z => ?_⟩
  · rw [← HasSquareOver.mem_component_iff f (f.symm z) (p i), f.apply_symm_apply]
  · have hz := key (f z)
    rw [f.symm_apply_apply] at hz
    exact (hz.trans (h (f z))).trans
      (exists_congr fun i => HasSquareOver.mem_component_iff f z (p i))

/-- A moved handle carries the moved circles. -/
theorem Carried.move {a : C(Circle, L.carrier)} {b : C(Circle, M.carrier)}
    (h : Carried x (some a) (some b)) {a' : C(Circle, L'.carrier)} {b' : C(Circle, M'.carrier)}
    (ha : ∀ u, f (a' u) = a u) (hb : ∀ u, g (b u) = b' u) :
    Carried ((Hom.ofDiffeo f hf : L' ⟶ L) ≫ x ≫ (Hom.ofDiffeo g hg : M ⟶ M'))
      (some a') (some b') := by
  have e₁ : (f.symm.toHomeomorph : C(L.carrier, L'.carrier)).comp a = a' :=
    ContinuousMap.ext fun u => (congrArg f.symm (ha u).symm).trans (f.symm_apply_apply _)
  have e₂ : (g.toHomeomorph : C(M.carrier, M'.carrier)).comp b = b' :=
    ContinuousMap.ext hb
  rw [← e₁, ← e₂]
  exact h.translate (comm_move x f hf g hg)

/-- A continuous image of the feet depends only on the components of the feet. -/
theorem StandsOn.transfer {γ : C(Circle, M.carrier)} {p q : Bool → L.carrier}
    (hp : StandsOn x γ p) (hq : StandsOn x γ q) {x' : L' ⟶ M'} {γ' : C(Circle, M'.carrier)}
    (F : C(L.carrier, L'.carrier)) (h : StandsOn x' γ' (fun i => F (q i))) :
    StandsOn x' γ' (fun i => F (p i)) := by
  have cc : ∀ {a b : L.carrier}, a ∈ connectedComponent b →
      connectedComponent (F a) = connectedComponent (F b) := fun hab =>
    (connectedComponent_eq (F.continuous.image_connectedComponent_subset _ ⟨_, hab, rfl⟩)).symm
  refine fun z => (h z).trans ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · obtain ⟨j, hj⟩ := (hp (q i)).1 ((hq (q i)).2 ⟨i, mem_connectedComponent⟩)
    exact ⟨j, (cc hj) ▸ hi⟩
  · obtain ⟨j, hj⟩ := (hq (p i)).1 ((hp (p i)).2 ⟨i, mem_connectedComponent⟩)
    exact ⟨j, (cc hj) ▸ hi⟩

end BordismPresentation.Surgery

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

attribute [local instance] Canon.Bridge.symMon

section Pairs

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)

/-- The standard surface inside that with a further component in front. -/
def behindMap (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)) (g : ℕ)
    (hs : List ℕ) :
    C((standardSurface φ₀ hs).carrier, (standardSurface φ₀ (g :: hs)).carrier) :=
  (inSecond (componentValue φ₀ g) (closedValue φ₀ hs)).comp
    ⟨(surfaceEquiv (closedValue φ₀ hs)).symm,
      (surfaceEquiv (closedValue φ₀ hs)).symm.continuous⟩

/-- It is the second of two surfaces beside each other. -/
theorem behindMap_surfaceEquiv (g : ℕ) (hs : List ℕ) (z : (closedValue φ₀ hs).carrier) :
    behindMap φ₀ g hs (surfaceEquiv (closedValue φ₀ hs) z) =
      surfaceEquiv (closedValue φ₀ (g :: hs))
        (glueR (componentValue φ₀ g) (closedValue φ₀ hs) z) :=
  congrArg (inSecond (componentValue φ₀ g) (closedValue φ₀ hs))
    ((surfaceEquiv (closedValue φ₀ hs)).symm_apply_apply z)

/-- Cells behind a component are read behind it. -/
theorem ofClosed_whiskerLeft (g : ℕ) {hs hs' : List ℕ}
    (z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs') :
    ofClosed φ (hs := g :: hs) (hs' := g :: hs') (MappingClass.surface (dataOfModel φ) g ◁ z) =
      φ.sentence (closedComponentSentence g) ◁ ofClosed φ z := by
  have key : ∀ {X X' A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (hX : X = X') (hA : A = A') (hB : B = B') (e : X ≫ A = X' ≫ A') (e' : X' ≫ B' = X ≫ B)
      (z : A' ⟶ B'),
      eqToHom e ≫ (X' ◁ z) ≫ eqToHom e' = X ◁ (eqToHom hA ≫ z ≫ eqToHom hB.symm) := by
    rintro _ _ _ _ _ _ rfl rfl rfl _ _ z
    simp
  exact key (sentence_closedComponent_model φ g).symm (sentence_closedStandard_model φ hs)
    (sentence_closedStandard_model φ hs') _ _ z

include H in
/-- **A diffeomorphism with both values, behind a further component.** -/
theorem exists_behind_pair (g : ℕ) {A B : List ℕ}
    {f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier}
    {hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f}
    {z : closed (dataOfModel φ) A ⟶ closed (dataOfModel φ) B}
    {z' : closed (dataOfModel φ) B ⟶ closed (dataOfModel φ) A}
    (ez : mapValue H f hf = ofClosed φ z)
    (ez' : mapValue H f.symm (preserves_symm f hf) = ofClosed φ z') :
    ∃ (F : (standardSurface φ₀ (g :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (g :: B)).carrier)
      (hF : (standardSurface φ₀ (g :: A)).orientation.Preserves
        (standardSurface φ₀ (g :: B)).orientation F),
      mapValue H F hF = ofClosed φ (hs := g :: A) (hs' := g :: B)
        (MappingClass.surface (dataOfModel φ) g ◁ z) ∧
      mapValue H F.symm (preserves_symm F hF) = ofClosed φ (hs := g :: B) (hs' := g :: A)
        (MappingClass.surface (dataOfModel φ) g ◁ z') ∧
      (∀ w, F (surfaceEquiv (closedValue φ₀ (g :: A))
          (glueL (componentValue φ₀ g) (closedValue φ₀ A) w)) =
        surfaceEquiv (closedValue φ₀ (g :: B))
          (glueL (componentValue φ₀ g) (closedValue φ₀ B) w)) ∧
      ∀ v, F (behindMap φ₀ g A v) = behindMap φ₀ g B (f v) := by
  obtain ⟨F, hF, eF, hl, hr⟩ := exists_behind_points H g f hf
  obtain ⟨G, hG, eG, hl', hr'⟩ := exists_behind_points H g f.symm (preserves_symm f hf)
  have hv : ∀ v, F (behindMap φ₀ g A v) = behindMap φ₀ g B (f v) := fun v => by
    obtain ⟨y, rfl⟩ : ∃ y, surfaceEquiv (closedValue φ₀ A) y = v :=
      ⟨_, (surfaceEquiv (closedValue φ₀ A)).apply_symm_apply v⟩
    rw [behindMap_surfaceEquiv]
    exact (hr y).trans rfl
  have hv' : ∀ v, G (behindMap φ₀ g B v) = behindMap φ₀ g A (f.symm v) := fun v => by
    obtain ⟨y, rfl⟩ : ∃ y, surfaceEquiv (closedValue φ₀ B) y = v :=
      ⟨_, (surfaceEquiv (closedValue φ₀ B)).apply_symm_apply v⟩
    rw [behindMap_surfaceEquiv]
    exact (hr' y).trans rfl
  have hGF : ∀ v, F (G v) = v := fun v => by
    obtain ⟨y, rfl⟩ : ∃ y, surfaceEquiv (closedValue φ₀ (g :: B)) y = v :=
      ⟨_, (surfaceEquiv (closedValue φ₀ (g :: B))).apply_symm_apply v⟩
    rcases glue_cases (componentValue φ₀ g) (closedValue φ₀ B) y with ⟨w, rfl⟩ | ⟨y, rfl⟩
    · exact (congrArg F (hl' w)).trans (hl w)
    · rw [← behindMap_surfaceEquiv, hv', hv, f.apply_symm_apply]
  refine ⟨F, hF, eF.trans ((congrArg (_ ◁ ·) ez).trans (ofClosed_whiskerLeft g z).symm), ?_, hl, hv⟩
  refine (mapValue_eq_of_homotopic H F.symm G _ hG ?_).trans
    (eG.trans ((congrArg (_ ◁ ·) ez').trans (ofClosed_whiskerLeft g z').symm))
  refine Eq.subst (motive := fun c => ContinuousMap.Homotopic _ c)
    (ContinuousMap.ext fun v => ?_) (ContinuousMap.Homotopic.refl _)
  show F.symm v = G v
  rw [← F.symm_apply_apply (G v), hGF]

include H in
/-- **The exchange with both values.** -/
theorem exists_swap_pair (a b : ℕ) (hs : List ℕ) :
    ∃ (σ : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (b :: a :: hs)).carrier)
      (hσ : (standardSurface φ₀ (a :: b :: hs)).orientation.Preserves
        (standardSurface φ₀ (b :: a :: hs)).orientation σ),
      mapValue H σ hσ = ofClosed φ (Push.swapCell (dataOfModel φ) a b hs) ∧
      mapValue H σ.symm (preserves_symm σ hσ) = ofClosed φ (Push.swapCell (dataOfModel φ) b a hs) ∧
      (∀ w, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) w)) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueR (componentValue φ₀ b) (closedValue φ₀ (a :: hs))
            (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w))) ∧
      (∀ w, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
            (glueL (componentValue φ₀ b) (closedValue φ₀ hs) w))) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueL (componentValue φ₀ b) (closedValue φ₀ (a :: hs)) w)) ∧
      ∀ z, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
            (glueR (componentValue φ₀ b) (closedValue φ₀ hs) z))) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueR (componentValue φ₀ b) (closedValue φ₀ (a :: hs))
            (glueR (componentValue φ₀ a) (closedValue φ₀ hs) z)) := by
  obtain ⟨σ, hσ, e, h₁, h₂, h₃⟩ := exists_swap_points H a b hs
  refine ⟨σ, hσ, e, mapValue_symm_eq H e ?_, h₁, h₂, h₃⟩
  have key : ∀ {A B C' D' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (i : A ≅ B) (j : C' ≅ D') (p : B ⟶ C') (q : C' ⟶ B), p ≫ q = 𝟙 B →
      (i.hom ≫ p ≫ j.hom) ≫ j.inv ≫ q ≫ i.inv = 𝟙 A := by
    intro A B C' D' i j p q h
    simp [reassoc_of% h]
  exact key (α_ _ _ _).symm (α_ _ _ _) _ _ ((comp_whiskerRight _ _ _).symm.trans
    ((congrArg (Bicategory.whiskerRight · _) (Push.endUnitBraiding_cancel _ _)).trans
      (id_whiskerRight _ _)))

end Pairs

variable {J : Model.BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ}

/-- **A simple loop of the first component and one behind it** are apart. -/
theorem apart_inHead_behindMap {g : ℕ} {hs : List ℕ}
    {α : C(Circle, (componentValue (builtModel hA) g).carrier)} (hα : IsEmbedding α)
    {β : C(Circle, (standardSurface (builtModel hA) hs).carrier)} (hβ : IsEmbedding β) :
    Apart (some (inHead hA hs α)) (some ((behindMap (builtModel hA) g hs).comp β)) := by
  rintro _ ⟨⟩ _ ⟨⟩
  refine ⟨_, _, .refl _, .refl _, (isEmbedding_inFirst _ _).comp hα,
    (isEmbedding_inSecond _ _).comp
      ((surfaceEquiv _).symm.toHomeomorph.isEmbedding.comp hβ), ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨z, -⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1
    ((surfaceEquiv (closedValue (builtModel hA) (g :: hs))).injective
      (hv.symm : inFirst (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs) (α u) =
        inSecond (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs) _))
  exact IsEmpty.false z

/-- Equal cells. -/
theorem IsHandleValue.congr {hs hs' : List ℕ}
    {x : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs'}
    {γ : C(Circle, (standardSurface (builtModel hA) hs').carrier)}
    {z w : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'}
    {z' w' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs}
    (h : IsHandleValue hI hι H x γ z z') (e : w = z) (e' : w' = z') :
    IsHandleValue hI hι H x γ w w' :=
  e ▸ e' ▸ h

section Standard

variable (g : ℕ)

variable (hI hι H) in
/-- The handle inserted, behind a further component. -/
theorem exists_behind_genus (a : ℕ) (l : List ℕ) :
    ∃ (y : standardSurface (builtModel hA) (g :: a :: l) ⟶
        standardSurface (builtModel hA) (g :: (a + 1) :: l))
      (δ : C(Circle, (standardSurface (builtModel hA) (g :: (a + 1) :: l)).carrier)),
      IsHandleValue hI hι H (hs := g :: a :: l) (hs' := g :: (a + 1) :: l) y δ
        (MappingClass.surface (dataOfModel φ) g ◁
          (StandardHandle.genus (dataOfModel φ) a ▷ closed (dataOfModel φ) l))
        (MappingClass.surface (dataOfModel φ) g ◁
          (StandardHandle.lower (dataOfModel φ) a ▷ closed (dataOfModel φ) l)) ∧
      SameCircle δ ((behindMap (builtModel hA) g ((a + 1) :: l)).comp (genusBelt hI hA hι a l)) ∧
      (∀ p, StandsOn (Cell.cls (builtModel hA) (.genus a l)) (genusBelt hI hA hι a l) p →
        StandsOn y δ fun i => behindMap (builtModel hA) g (a :: l) (p i)) ∧
      ∀ α : C(Circle, (componentValue (builtModel hA) g).carrier),
        Carried y (some (inHead hA (a :: l) α)) (some (inHead hA ((a + 1) :: l) α)) := by
  obtain ⟨σ, hσ, eσ, eσ', σ₁, σ₂, -⟩ := exists_swap_pair H g a l
  have hT := exists_swap_pair H (a + 1) g l
  obtain ⟨τ, hτ, eτ, eτ', τ₁, τ₂, -⟩ := hT
  refine ⟨Hom.ofDiffeo σ hσ ≫ Cell.cls (builtModel hA) (.genus a (g :: l)) ≫ Hom.ofDiffeo τ hτ,
    (τ.toHomeomorph : C((standardSurface (builtModel hA) ((a + 1) :: g :: l)).carrier,
      (standardSurface (builtModel hA) (g :: (a + 1) :: l)).carrier)).comp
        (genusBelt hI hA hι a (g :: l)), ?_, ?_, fun p hp => ?_, fun α => ?_⟩
  · exact (IsHandleValue.move (.genus a (g :: l)) eσ eσ' eτ eτ').congr
      (Push.whiskerLeft_oneHandle _ g _ l) (Push.whiskerLeft_oneHandle _ g _ l)
  · refine ((sameCircle_genusBelt hA hι (g :: l) hI a).map _).trans
      (Eq.subst (motive := fun c => SameCircle c _) ?_
        ((sameCircle_genusBelt hA hι l hI a).map (behindMap (builtModel hA) g _)).symm)
    exact ContinuousMap.ext fun u => (behindMap_surfaceEquiv g _ _).trans (τ₁ _).symm
  · refine StandsOn.transfer hp (standsOn_genusBelt hA hι l hI a (neckLoop hA a 0 1)) _
      ((standsOn_move_iff σ hσ τ hτ).2 ?_)
    intro v
    refine (standsOn_genusBelt hA hι (g :: l) hI a (neckLoop hA a 0 1) v).trans
      (exists_congr fun i => ?_)
    exact iff_of_eq (congrArg (fun q => v ∈ connectedComponent q)
      ((congrArg σ (behindMap_surfaceEquiv g _ _)).trans (σ₂ _)).symm)
  · exact Carried.move σ hσ τ hτ (carried_genus_inTail hA a (g :: l) (inNext hA l g α))
      (fun u => σ₁ (α u)) fun u => τ₂ (α u)

variable (H) in
/-- A component brought behind the next two, with both values. -/
theorem exists_front_pair (a b : ℕ) (l : List ℕ) :
    ∃ (σ : (standardSurface (builtModel hA) (g :: a :: b :: l)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hA) (a :: b :: g :: l)).carrier)
      (hσ : (standardSurface (builtModel hA) (g :: a :: b :: l)).orientation.Preserves
        (standardSurface (builtModel hA) (a :: b :: g :: l)).orientation σ),
      mapValue H σ hσ = ofClosed φ (hs := g :: a :: b :: l) (hs' := a :: b :: g :: l)
        (Push.swapCell (dataOfModel φ) g a (b :: l) ≫
          (MappingClass.surface (dataOfModel φ) a ◁ Push.swapCell (dataOfModel φ) g b l :
            closed (dataOfModel φ) (a :: g :: b :: l) ⟶
              closed (dataOfModel φ) (a :: b :: g :: l))) ∧
      mapValue H σ.symm (preserves_symm σ hσ) =
        ofClosed φ (hs := a :: b :: g :: l) (hs' := g :: a :: b :: l)
          ((MappingClass.surface (dataOfModel φ) a ◁ Push.swapCell (dataOfModel φ) b g l :
            closed (dataOfModel φ) (a :: b :: g :: l) ⟶
              closed (dataOfModel φ) (a :: g :: b :: l)) ≫
            Push.swapCell (dataOfModel φ) a g (b :: l)) ∧
      (∀ w, σ (surfaceEquiv (closedValue (builtModel hA) (g :: a :: b :: l))
          (glueL (componentValue (builtModel hA) g) (closedValue (builtModel hA)
            (a :: b :: l)) w)) =
        inSecond (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: g :: l))
          (glueR (componentValue (builtModel hA) b) (closedValue (builtModel hA) (g :: l))
            (glueL (componentValue (builtModel hA) g) (closedValue (builtModel hA) l) w))) ∧
      (∀ w, σ (behindMap (builtModel hA) g (a :: b :: l)
          (inFirst (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: l)) w)) =
        inFirst (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: g :: l)) w) ∧
      ∀ w, σ (behindMap (builtModel hA) g (a :: b :: l)
          (inSecond (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: l))
            (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) l) w))) =
        inSecond (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: g :: l))
          (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) (g :: l)) w) := by
  obtain ⟨σ, hσ, eσ, eσ', σ₁, σ₂, σ₃⟩ := exists_swap_pair H g a (b :: l)
  obtain ⟨π, hπ, eπ, eπ', π₁, π₂, -⟩ := exists_swap_pair H g b l
  obtain ⟨P, hP, eP, eP', P₁, P₂⟩ := exists_behind_pair H a eπ eπ'
  refine ⟨σ.trans P, preserves_trans hσ hP, ?_, ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · refine (diffeoValue_trans (Z := standardSurface _)
      (obj := fun A => φ.sentence (closedStandard A)) _
      (fun hx hy => StandardAction.map_comp H hx hy) σ hσ P hP).symm.trans ?_
    exact (congrArg₂ CategoryStruct.comp eσ eP).trans (ofClosed_comp φ _ _).symm
  · refine (diffeoValue_trans (Z := standardSurface _)
      (obj := fun A => φ.sentence (closedStandard A)) _
      (fun hx hy => StandardAction.map_comp H hx hy) P.symm (preserves_symm P hP) σ.symm
      (preserves_symm σ hσ)).symm.trans ?_
    exact (congrArg₂ CategoryStruct.comp eP' eσ').trans (ofClosed_comp φ _ _).symm
  · exact (congrArg P ((σ₁ w).trans (behindMap_surfaceEquiv a _ _).symm)).trans ((P₂ _).trans
      ((congrArg (behindMap _ a _) (π₁ w)).trans (behindMap_surfaceEquiv a _ _)))
  · exact (congrArg P ((congrArg σ (behindMap_surfaceEquiv g _ _)).trans (σ₂ _))).trans (P₁ _)
  · exact (congrArg P (((congrArg σ (behindMap_surfaceEquiv g _ _)).trans (σ₃ _)).trans
      (behindMap_surfaceEquiv a _ _).symm)).trans ((P₂ _).trans
        ((congrArg (behindMap _ a _) (π₂ w)).trans (behindMap_surfaceEquiv a _ _)))

variable (hI hι H) in
/-- Two components joined, behind a further component. -/
theorem exists_behind_join (a b : ℕ) (l : List ℕ) :
    ∃ (y : standardSurface (builtModel hA) (g :: a :: b :: l) ⟶
        standardSurface (builtModel hA) (g :: (b + a) :: l))
      (δ : C(Circle, (standardSurface (builtModel hA) (g :: (b + a) :: l)).carrier)),
      IsHandleValue hI hι H (hs := g :: a :: b :: l) (hs' := g :: (b + a) :: l) y δ
        (MappingClass.surface (dataOfModel φ) g ◁ StandardHandle.joinFirst (dataOfModel φ) a b l)
        (MappingClass.surface (dataOfModel φ) g ◁
          StandardHandle.splitFirst (dataOfModel φ) a b l) ∧
      SameCircle δ ((behindMap (builtModel hA) g ((b + a) :: l)).comp (joinBelt hI hA a b l)) ∧
      (∀ p, StandsOn (Cell.cls (builtModel hA) (.join a b l)) (joinBelt hI hA a b l) p →
        StandsOn y δ fun i => behindMap (builtModel hA) g (a :: b :: l) (p i)) ∧
      ∀ α : C(Circle, (componentValue (builtModel hA) g).carrier),
        Carried y (some (inHead hA (a :: b :: l) α)) (some (inHead hA ((b + a) :: l) α)) := by
  obtain ⟨σ, hσ, eσ, eσ', σ₁, σ₂, σ₃⟩ := exists_front_pair H g a b l
  have hT := exists_swap_pair H (b + a) g l
  obtain ⟨τ, hτ, eτ, eτ', τ₁, τ₂, -⟩ := hT
  refine ⟨Hom.ofDiffeo σ hσ ≫ Cell.cls (builtModel hA) (.join a b (g :: l)) ≫ Hom.ofDiffeo τ hτ,
    (τ.toHomeomorph : C((standardSurface (builtModel hA) ((b + a) :: g :: l)).carrier,
      (standardSurface (builtModel hA) (g :: (b + a) :: l)).carrier)).comp
        (joinBelt hI hA a b (g :: l)), ?_, ?_, fun p hp => ?_, fun α => ?_⟩
  · exact (IsHandleValue.move (.join a b (g :: l)) eσ eσ' eτ eτ').congr
      ((Push.whiskerLeft_twoToOne _ g _ l).trans (Category.assoc _ _ _).symm)
      (Push.whiskerLeft_oneToTwo _ g _ l)
  · refine ((sameCircle_joinBelt hA (g :: l) hI a b).map _).trans
      (Eq.subst (motive := fun c => SameCircle c _) ?_
        ((sameCircle_joinBelt hA l hI a b).map (behindMap (builtModel hA) g _)).symm)
    exact ContinuousMap.ext fun u => (behindMap_surfaceEquiv g _ _).trans (τ₁ _).symm
  · refine StandsOn.transfer hp
      (standsOn_joinBelt hA l hI a b (neckLoop hA a 0 1) (neckLoop hA b 0 1)) _
      ((standsOn_move_iff σ hσ τ hτ).2 ?_)
    intro v
    refine (standsOn_joinBelt hA (g :: l) hI a b (neckLoop hA a 0 1) (neckLoop hA b 0 1) v).trans
      (exists_congr fun i => ?_)
    cases i
    · exact iff_of_eq (congrArg (fun q => v ∈ connectedComponent q) (σ₂ _).symm)
    · exact iff_of_eq (congrArg (fun q => v ∈ connectedComponent q) (σ₃ _).symm)
  · exact Carried.move σ hσ τ hτ (carried_join_inTail hA a b (g :: l) (inNext hA l g α))
      (fun u => σ₁ (α u)) fun u => τ₂ (α u)

end Standard

/-- **A handle behind a further component.** -/
theorem IsHandleValue.exists_behind {hs hs' : List ℕ}
    {x : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) hs'}
    {γ : C(Circle, (standardSurface (builtModel hA) hs').carrier)}
    {z : closed (dataOfModel φ) hs ⟶ closed (dataOfModel φ) hs'}
    {z' : closed (dataOfModel φ) hs' ⟶ closed (dataOfModel φ) hs}
    (h : IsHandleValue hI hι H x γ z z') (g : ℕ) :
    ∃ (y : standardSurface (builtModel hA) (g :: hs) ⟶
        standardSurface (builtModel hA) (g :: hs'))
      (δ : C(Circle, (standardSurface (builtModel hA) (g :: hs')).carrier)),
      IsHandleValue hI hι H (hs := g :: hs) (hs' := g :: hs') y δ
        (MappingClass.surface (dataOfModel φ) g ◁ z)
        (MappingClass.surface (dataOfModel φ) g ◁ z') ∧
      SameCircle δ ((behindMap (builtModel hA) g hs').comp γ) ∧
      (∀ p, StandsOn x γ p → StandsOn y δ fun i => behindMap (builtModel hA) g hs (p i)) ∧
      ∀ α : C(Circle, (componentValue (builtModel hA) g).carrier),
        Carried y (some (inHead hA hs α)) (some (inHead hA hs' α)) := by
  induction h with
  | genus a l => exact exists_behind_genus hI hι H g a l
  | join a b l => exact exists_behind_join hI hι H g a b l
  | @move hs₀ hs hs' hs₁ x γ z z' f hf k hk m m' n n' hx hm hm' hn hn' ih =>
    obtain ⟨y, δ, hy, hδ, hs'', hα⟩ := ih
    obtain ⟨F, hF, eF, eF', F₁, F₂⟩ := exists_behind_pair H g hm hm'
    obtain ⟨K, hK, eK, eK', K₁, K₂⟩ := exists_behind_pair H g hn hn'
    refine ⟨Hom.ofDiffeo F hF ≫ y ≫ Hom.ofDiffeo K hK,
      (K.toHomeomorph : C((standardSurface (builtModel hA) (g :: hs')).carrier,
        (standardSurface (builtModel hA) (g :: hs₁)).carrier)).comp δ, ?_, ?_,
      fun p hp => (standsOn_move_iff F hF K hK).2 ?_, fun α => ?_⟩
    · simp only [whiskerLeft_comp]
      exact hy.move eF eF' eK eK'
    · exact (hδ.map _).trans (Eq.subst (motive := fun c => SameCircle c _)
        (ContinuousMap.ext fun u => (K₂ (γ u)).symm) (SameCircle.refl _))
    · rw [funext fun i => F₂ (p i)]
      exact hs'' _ ((standsOn_move_iff f hf k hk).1 hp)
    · exact Carried.move F hF K hK (hα α) (fun u => F₁ (α u)) fun u => K₁ (α u)

end BordismPresentation.StandardPiece

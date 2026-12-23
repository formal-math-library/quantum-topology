/-
Composites of exact functors of complexes in which some factors are cones.
-/
import Canon.Lemmas.Algebra.Homology.MappingConeSpan
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Composites of exact functors in which some factors are cones

A program applies exact functors of complexes to a starting complex, one after the other, and
among them crossings: natural short exact sequences `Φ_A ⟶ Φ_B ⊞ Φ_P ⟶ Φ_X` with `Φ_P` acyclic.
At every exact functor `Ψ` on the last category the value of the program is connected by two
natural quasi-isomorphisms with the iterated cone of the values at the vertices of a cube, one for
each choice of `Φ_A` or `Φ_B` at the crossings.  No compatibility of the functors with shifts or
cones is needed.

## Main definitions and results

* `CochainComplex.ConeProgram`, `ConeProgram.result`, `ConeProgram.vertex`
* `ConeProgram.iteratedCone`
* `ConeProgram.quasiIso_toResult`, `ConeProgram.quasiIso_toIteratedCone`
* `ConeProgram.quasiIso_iteratedCone_map`
-/

open CategoryTheory Category Limits

noncomputable section

universe v u v' u'

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- A functor of complexes that keeps sums, short exact sequences and quasi-isomorphisms. -/
structure IsExactOnComplexes (F : CochainComplex A ℤ ⥤ CochainComplex B ℤ) : Prop where
  additive : F.Additive
  shortExact {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) :
    ∀ [F.Additive], (S.map F).ShortExact
  quasiIso {K L : CochainComplex A ℤ} (f : K ⟶ L) : QuasiIso f → QuasiIso (F.map f)

theorem IsExactOnComplexes.comp {C : Type*} [Category* C] [Abelian C]
    {F : CochainComplex A ℤ ⥤ CochainComplex B ℤ} {G : CochainComplex B ℤ ⥤ CochainComplex C ℤ}
    (hF : IsExactOnComplexes F) (hG : IsExactOnComplexes G) : IsExactOnComplexes (F ⋙ G) :=
  have := hF.additive
  have := hG.additive
  { additive := inferInstance
    shortExact := fun hS => hG.shortExact (hF.shortExact hS)
    quasiIso := fun f h => hG.quasiIso _ (hF.quasiIso f h) }

/-- An acyclic complex is one whose zero endomorphism is a quasi-isomorphism. -/
theorem acyclic_iff_quasiIso_zero {K : CochainComplex A ℤ} :
    K.Acyclic ↔ QuasiIso (0 : K ⟶ K) := by
  rw [quasiIso_iff]
  refine forall_congr' fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_zero,
    HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact ⟨fun h => ⟨0, by rw [zero_comp, h], by rw [zero_comp, h]⟩,
    fun h => by rw [← IsIso.hom_inv_id (0 : K.homology n ⟶ K.homology n), zero_comp]⟩

theorem IsExactOnComplexes.acyclic {F : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    (hF : IsExactOnComplexes F) {K : CochainComplex A ℤ} (hK : K.Acyclic) : (F.obj K).Acyclic := by
  have := hF.additive
  rw [acyclic_iff_quasiIso_zero] at hK ⊢
  simpa using hF.quasiIso _ hK

/-- The projection from a sum with an acyclic complex is a quasi-isomorphism. -/
theorem quasiIso_biprod_fst {L P : CochainComplex A ℤ} (hP : P.Acyclic) :
    QuasiIso (biprod.fst : L ⊞ P ⟶ L) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨HomologicalComplex.homologyMap biprod.inl n, ?_,
    by rw [← HomologicalComplex.homologyMap_comp, biprod.inl_fst,
      HomologicalComplex.homologyMap_id]⟩
  have h : HomologicalComplex.homologyMap (biprod.snd : L ⊞ P ⟶ P) n = 0 :=
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hP n)).eq_of_tgt _ _
  rw [← HomologicalComplex.homologyMap_id, ← biprod.total, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_comp biprod.snd, h, zero_comp, add_zero,
    HomologicalComplex.homologyMap_comp]

end CochainComplex

namespace CategoryTheory

variable {E : Type*} [Category* E] {A : Type u} [Category.{v} A] [Abelian A]

/-- The cones of a natural map of functors into complexes. -/
def coneFunctor {F G : E ⥤ CochainComplex A ℤ} (η : F ⟶ G) : E ⥤ CochainComplex A ℤ where
  obj X := CochainComplex.mappingCone (η.app X)
  map f := CochainComplex.mappingCone.map _ _ (F.map f) (G.map f) (η.naturality f).symm
  map_id X := by simp [CochainComplex.mappingCone.map_id]
  map_comp f g := by simp [← CochainComplex.mappingCone.map_comp]

section Span

variable {F G H : E ⥤ CochainComplex A ℤ} (η : F ⟶ G) (θ : F ⟶ H)

/-- The map whose cokernel is the pushout of a span, made injective by a cone of an identity. -/
abbrev spanLift (X : E) :
    F.obj X ⟶ (G.obj X ⊞ H.obj X) ⊞ CochainComplex.mappingCone (𝟙 (F.obj X)) :=
  biprod.lift (biprod.lift (η.app X) (-θ.app X)) (-CochainComplex.mappingCone.inr (𝟙 (F.obj X)))

/-- The pushout at an object. -/
abbrev spanObj (X : E) : CochainComplex A ℤ :=
  cokernel (spanLift η θ X)

/-- The first corner in the pushout. -/
def spanSnd (X : E) : G.obj X ⟶ spanObj η θ X :=
  biprod.inl ≫ biprod.inl ≫ cokernel.π _

/-- The second corner in the pushout. -/
def spanAux (X : E) : H.obj X ⟶ spanObj η θ X :=
  biprod.inr ≫ biprod.inl ≫ cokernel.π _

/-- The cone of the identity in the pushout. -/
def spanCone (X : E) : CochainComplex.mappingCone (𝟙 (F.obj X)) ⟶ spanObj η θ X :=
  biprod.inr ≫ cokernel.π _

variable {η θ} in
theorem spanObj_hom_ext {X : E} {W : CochainComplex A ℤ} {f g : spanObj η θ X ⟶ W}
    (h₁ : spanSnd η θ X ≫ f = spanSnd η θ X ≫ g) (h₂ : spanAux η θ X ≫ f = spanAux η θ X ≫ g)
    (h₃ : spanCone η θ X ≫ f = spanCone η θ X ≫ g) : f = g := by
  simp only [spanSnd, spanAux, spanCone, assoc] at h₁ h₂ h₃
  exact coequalizer.hom_ext (biprod.hom_ext' _ _ (biprod.hom_ext' _ _ h₁ h₂) h₃)

/-- A map out of the pushout. -/
def spanDesc {X : E} {W : CochainComplex A ℤ} (g : G.obj X ⟶ W) (h : H.obj X ⟶ W)
    (k : CochainComplex.mappingCone (𝟙 (F.obj X)) ⟶ W)
    (w : η.app X ≫ g = θ.app X ≫ h + CochainComplex.mappingCone.inr (𝟙 (F.obj X)) ≫ k) :
    spanObj η θ X ⟶ W :=
  cokernel.desc _ (biprod.desc (biprod.desc g h) k) (by
    simp only [biprod.lift_desc, Preadditive.neg_comp, w]
    abel)

@[reassoc (attr := simp)]
theorem spanSnd_spanDesc {X : E} {W : CochainComplex A ℤ} (g : G.obj X ⟶ W) (h : H.obj X ⟶ W)
    (k : CochainComplex.mappingCone (𝟙 (F.obj X)) ⟶ W) (w) :
    spanSnd η θ X ≫ spanDesc η θ g h k w = g := by
  simp [spanSnd, spanDesc]

@[reassoc (attr := simp)]
theorem spanAux_spanDesc {X : E} {W : CochainComplex A ℤ} (g : G.obj X ⟶ W) (h : H.obj X ⟶ W)
    (k : CochainComplex.mappingCone (𝟙 (F.obj X)) ⟶ W) (w) :
    spanAux η θ X ≫ spanDesc η θ g h k w = h := by
  simp [spanAux, spanDesc]

@[reassoc (attr := simp)]
theorem spanCone_spanDesc {X : E} {W : CochainComplex A ℤ} (g : G.obj X ⟶ W) (h : H.obj X ⟶ W)
    (k : CochainComplex.mappingCone (𝟙 (F.obj X)) ⟶ W) (w) :
    spanCone η θ X ≫ spanDesc η θ g h k w = k := by
  simp [spanCone, spanDesc]

theorem span_w (X : E) : η.app X ≫ spanSnd η θ X =
    θ.app X ≫ spanAux η θ X + CochainComplex.mappingCone.inr (𝟙 (F.obj X)) ≫ spanCone η θ X := by
  have h := cokernel.condition (spanLift η θ X)
  simp only [spanLift, biprod.lift_eq, Preadditive.add_comp, Preadditive.neg_comp, assoc] at h
  rw [← sub_eq_zero, spanSnd, spanAux, spanCone]
  exact Eq.trans (by abel) h

/-- The pushout of a span of functors into complexes, made injective by the cone of the identity of
its apex. -/
def spanFunctor : E ⥤ CochainComplex A ℤ where
  obj X := spanObj η θ X
  map {X Y} f := spanDesc η θ (G.map f ≫ spanSnd η θ Y) (H.map f ≫ spanAux η θ Y)
    (CochainComplex.mappingCone.map _ _ (F.map f) (F.map f) (by simp) ≫ spanCone η θ Y) (by
      rw [← η.naturality_assoc, ← θ.naturality_assoc, span_w, Preadditive.comp_add]
      simp [CochainComplex.mappingCone.map])
  map_id X := spanObj_hom_ext (by simp) (by simp)
    (by simp [CochainComplex.mappingCone.map_id])
  map_comp f g := spanObj_hom_ext (by simp) (by simp)
    (by simp [← CochainComplex.mappingCone.map_comp_assoc])

instance (X : E) : Mono (spanLift η θ X) := by
  have : Mono (CochainComplex.mappingCone.inr (𝟙 (F.obj X))) := by
    refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
    exact (SplitMono.mk _ (CochainComplex.mappingCone.inr_f_snd_v _ n)).mono
  have : Mono (spanLift η θ X ≫ biprod.snd) := by
    rw [biprod.lift_snd]
    infer_instance
  exact mono_of_mono _ biprod.snd

/-- The short complex whose cokernel is the pushout. -/
abbrev spanShortComplex (X : E) : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (spanLift η θ X) (cokernel.π _) (cokernel.condition _)

theorem shortExact_spanShortComplex (X : E) : (spanShortComplex η θ X).ShortExact :=
  .mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance

end Span

end CategoryTheory

namespace CochainComplex

variable {I : Type*} {M : I → Type u} [∀ i, Category.{v} (M i)] [∀ i, Abelian (M i)]

/-- The four functors of a crossing and their square. -/
structure CrossingFunctors (M : I → Type u) [∀ i, Category.{v} (M i)] [∀ i, Abelian (M i)] (i : I)
    where
  /-- The functor of the first resolution. -/
  fst : CochainComplex (M i) ℤ ⥤ CochainComplex (M i) ℤ
  /-- The functor of the second resolution. -/
  snd : CochainComplex (M i) ℤ ⥤ CochainComplex (M i) ℤ
  /-- An acyclic valued functor that the first one maps into. -/
  aux : CochainComplex (M i) ℤ ⥤ CochainComplex (M i) ℤ
  /-- The functor of the crossing. -/
  total : CochainComplex (M i) ℤ ⥤ CochainComplex (M i) ℤ
  /-- The map between the resolutions. -/
  edge : fst ⟶ snd
  toAux : fst ⟶ aux
  ofSnd : snd ⟶ total
  ofAux : aux ⟶ total
  w : edge ≫ ofSnd = toAux ≫ ofAux

/-- The square of a crossing as a short complex at an object. -/
@[reducible]
def CrossingFunctors.shortComplex {i : I} (c : CrossingFunctors M i)
    (X : CochainComplex (M i) ℤ) : ShortComplex (CochainComplex (M i) ℤ) :=
  ShortComplex.mk (biprod.lift (c.edge.app X) (-c.toAux.app X))
    (biprod.desc (c.ofSnd.app X) (c.ofAux.app X)) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← NatTrans.comp_app, c.w, NatTrans.comp_app,
        add_neg_cancel])

/-- Functors applied one after the other to a complex, crossings among them. -/
inductive ConeProgram (M : I → Type u) [∀ i, Category.{v} (M i)] [∀ i, Abelian (M i)] :
    I → Type _
  | start (i : I) (O : CochainComplex (M i) ℤ) : ConeProgram M i
  | step {i j : I} (Φ : CochainComplex (M i) ℤ ⥤ CochainComplex (M j) ℤ)
      (p : ConeProgram M i) : ConeProgram M j
  | cross {i : I} (c : CrossingFunctors M i) (p : ConeProgram M i) : ConeProgram M i

namespace ConeProgram

/-- The number of crossings. -/
def count : ∀ {i : I}, ConeProgram M i → ℕ
  | _, start _ _ => 0
  | _, step _ p => p.count
  | _, cross _ p => p.count + 1

/-- The value. -/
def result : ∀ {i : I}, ConeProgram M i → CochainComplex (M i) ℤ
  | _, start _ O => O
  | _, step Φ p => Φ.obj p.result
  | _, cross c p => c.total.obj p.result

/-- The choices of a resolution at each crossing, the last crossing last. -/
@[reducible]
def States : ∀ {i : I}, ConeProgram M i → Type
  | _, start _ _ => Unit
  | _, step _ p => p.States
  | _, cross _ p => p.States × Bool

/-- The number of crossings at which the second resolution is chosen. -/
def height : ∀ {i : I} (p : ConeProgram M i), p.States → ℕ
  | _, start _ _, _ => 0
  | _, step _ p, s => p.height s
  | _, cross _ p, s => p.height s.1 + s.2.toNat

/-- The value with a resolution chosen at each crossing. -/
def vertex : ∀ {i : I} (p : ConeProgram M i), p.States → CochainComplex (M i) ℤ
  | _, start _ O, _ => O
  | _, step Φ p, s => Φ.obj (p.vertex s)
  | _, cross c p, s => (bif s.2 then c.snd else c.fst).obj (p.vertex s.1)

/-- Exact functors, short exact squares and acyclic auxiliary values. -/
inductive IsExact : ∀ {i : I}, ConeProgram M i → Prop
  | start (i : I) (O : CochainComplex (M i) ℤ) : IsExact (.start i O)
  | step {i j : I} {Φ : CochainComplex (M i) ℤ ⥤ CochainComplex (M j) ℤ} {p : ConeProgram M i} :
      IsExactOnComplexes Φ → IsExact p → IsExact (.step Φ p)
  | cross {i : I} {c : CrossingFunctors M i} {p : ConeProgram M i} :
      IsExactOnComplexes c.fst → IsExactOnComplexes c.snd → IsExactOnComplexes c.aux →
      (∀ X, (c.shortComplex X).ShortExact) → (∀ X, (c.aux.obj X).Acyclic) → IsExact p →
      IsExact (.cross c p)

variable (A : Type u') [Category.{v'} A] [Abelian A]

/-- Composing with a fixed functor in front. -/
abbrev precomp {i j : I} (Φ : CochainComplex (M i) ℤ ⥤ CochainComplex (M j) ℤ) :
    (CochainComplex (M j) ℤ ⥤ CochainComplex A ℤ) ⥤
      CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ :=
  (Functor.whiskeringLeft _ _ _).obj Φ

/-- The iterated cone of the values at the vertices, as a functor of the last functor. -/
def iteratedCone : ∀ {i : I}, ConeProgram M i →
    (CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ) ⥤ CochainComplex A ℤ
  | _, start _ O => (evaluation _ _).obj O
  | _, step Φ p => precomp A Φ ⋙ iteratedCone p
  | _, cross c p =>
    coneFunctor (Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map c.edge) (iteratedCone p))

/-- A functor between the value and the iterated cone. -/
def middle : ∀ {i : I}, ConeProgram M i →
    (CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ) ⥤ CochainComplex A ℤ
  | _, start _ O => (evaluation _ _).obj O
  | _, step Φ p => precomp A Φ ⋙ middle p
  | _, cross c p =>
    spanFunctor (Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map c.edge) (middle p))
      (Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map c.toAux) (middle p))

/-- The middle maps to the value. -/
def toResult : ∀ {i : I} (p : ConeProgram M i),
    middle A p ⟶ (evaluation _ _).obj p.result
  | _, start _ _ => 𝟙 _
  | _, step Φ p =>
    { app := fun Ψ => (toResult p).app (Φ ⋙ Ψ)
      naturality := fun _ _ α => (toResult p).naturality (Functor.whiskerLeft Φ α) }
  | _, cross c p =>
    { app := fun Ψ => spanDesc _ _ ((toResult p).app (c.snd ⋙ Ψ) ≫ Ψ.map (c.ofSnd.app p.result))
        ((toResult p).app (c.aux ⋙ Ψ) ≫ Ψ.map (c.ofAux.app p.result)) 0
        (by
          have h₁ := (toResult p).naturality
            (((Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.edge).app Ψ)
          have h₂ := (toResult p).naturality
            (((Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.toAux).app Ψ)
          have hw := congrArg Ψ.map (NatTrans.congr_app c.w p.result)
          dsimp at h₁ h₂ hw ⊢
          simp only [Functor.map_comp] at hw
          rw [comp_zero, add_zero, reassoc_of% h₁, reassoc_of% h₂]
          exact congrArg ((toResult p).app (c.fst ⋙ Ψ) ≫ ·) hw)
      naturality := fun Ψ Ψ' α => by
        have h₁ := (toResult p).naturality (Functor.whiskerLeft c.snd α)
        have h₂ := (toResult p).naturality (Functor.whiskerLeft c.aux α)
        dsimp at h₁ h₂
        dsimp only [middle, spanFunctor, evaluation_obj_map]
        refine spanObj_hom_ext ?_ ?_ ?_
        · refine Eq.trans ?_ (spanSnd_spanDesc_assoc ..).symm
          erw [spanSnd_spanDesc_assoc, assoc, spanSnd_spanDesc, reassoc_of% h₁]
          exact congrArg ((toResult p).app (c.snd ⋙ Ψ) ≫ ·) (α.naturality _).symm |>.trans
            (assoc _ _ _).symm
        · refine Eq.trans ?_ (spanAux_spanDesc_assoc ..).symm
          erw [spanAux_spanDesc_assoc, assoc, spanAux_spanDesc, reassoc_of% h₂]
          exact congrArg ((toResult p).app (c.aux ⋙ Ψ) ≫ ·) (α.naturality _).symm |>.trans
            (assoc _ _ _).symm
        · refine Eq.trans ?_ (spanCone_spanDesc_assoc ..).symm
          erw [spanCone_spanDesc_assoc, assoc, spanCone_spanDesc, comp_zero, zero_comp] }

/-- The middle maps to the iterated cone. -/
def toIteratedCone : ∀ {i : I} (p : ConeProgram M i), middle A p ⟶ iteratedCone A p
  | _, start _ _ => 𝟙 _
  | _, step Φ p => Functor.whiskerLeft (precomp A Φ) (toIteratedCone p)
  | _, cross c p =>
    let δ := (Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.edge
    let η := Functor.whiskerRight δ (iteratedCone A p)
    { app := fun Ψ => spanDesc _ _ ((toIteratedCone p).app (c.snd ⋙ Ψ) ≫ mappingCone.inr (η.app Ψ)) 0
        (mappingCone.map _ _ ((toIteratedCone p).app (c.fst ⋙ Ψ))
          ((toIteratedCone p).app (c.fst ⋙ Ψ) ≫ η.app Ψ) (id_comp _))
        (by
          have h := (toIteratedCone p).naturality (δ.app Ψ)
          dsimp [δ, η] at h ⊢
          simp only [comp_zero, zero_add, mappingCone.map, assoc]
          exact ((reassoc_of% h) _).trans (mappingCone.inr_desc ..).symm)
      naturality := fun Ψ Ψ' α => by
        have h₁ := (toIteratedCone p).naturality (Functor.whiskerLeft c.snd α)
        have h₂ := (toIteratedCone p).naturality (Functor.whiskerLeft c.fst α)
        have h₃ := (Functor.whiskerRight δ (iteratedCone A p)).naturality α
        dsimp at h₁ h₂ h₃
        dsimp only [middle, iteratedCone, spanFunctor, coneFunctor]
        refine spanObj_hom_ext ?_ ?_ ?_
        · refine Eq.trans ?_ (spanSnd_spanDesc_assoc ..).symm
          erw [spanSnd_spanDesc_assoc, assoc, spanSnd_spanDesc, reassoc_of% h₁]
          rw [assoc]
          exact congrArg ((toIteratedCone p).app (c.snd ⋙ Ψ) ≫ ·) (mappingCone.inr_desc ..).symm
        · refine Eq.trans ?_ (spanAux_spanDesc_assoc ..).symm
          erw [spanAux_spanDesc_assoc, assoc, spanAux_spanDesc, comp_zero, zero_comp]
        · refine Eq.trans ?_ (spanCone_spanDesc_assoc ..).symm
          erw [spanCone_spanDesc_assoc, assoc, spanCone_spanDesc, ← mappingCone.map_comp,
            ← mappingCone.map_comp]
          congr 1
          dsimp [η, δ]
          erw [reassoc_of% h₂]
          rw [h₃, assoc] }

/-- **The middle computes the value.** -/
theorem quasiIso_toResult : ∀ {i : I} {p : ConeProgram M i}, p.IsExact →
    ∀ {Ψ : CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ}, IsExactOnComplexes Ψ →
      QuasiIso ((toResult A p).app Ψ)
  | _, _, .start i O, Ψ, _ => inferInstanceAs (QuasiIso (𝟙 (Ψ.obj O)))
  | _, _, .step hΦ hp, Ψ, hΨ => quasiIso_toResult hp (hΦ.comp hΨ)
  | _, _, .cross (c := c) (p := p) hf hs ha hc hac hp, Ψ, hΨ => by
    have := hΨ.additive
    let R := p.result
    let g₁ : (middle A p).obj (c.fst ⋙ Ψ) ⟶ Ψ.obj (c.fst.obj R) := (toResult A p).app _
    let g₂ : (middle A p).obj (c.snd ⋙ Ψ) ⟶ Ψ.obj (c.snd.obj R) := (toResult A p).app _
    let g₃ : (middle A p).obj (c.aux ⋙ Ψ) ⟶ Ψ.obj (c.aux.obj R) := (toResult A p).app _
    have h₁ : QuasiIso g₁ := quasiIso_toResult hp (hf.comp hΨ)
    have h₂ : QuasiIso g₂ := quasiIso_toResult hp (hs.comp hΨ)
    have h₃ : QuasiIso g₃ := quasiIso_toResult hp (ha.comp hΨ)
    have hP : ((middle A p).obj (c.aux ⋙ Ψ)).Acyclic := fun n =>
      (exactAt_iff_of_quasiIsoAt g₃ n).2 (hΨ.acyclic (hac R) n)
    let δ := (Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.edge
    let ε := (Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.toAux
    have e₁ : (middle A p).map (δ.app Ψ) ≫ g₂ = g₁ ≫ Ψ.map (c.edge.app R) :=
      (toResult A p).naturality (δ.app Ψ)
    have e₂ : (middle A p).map (ε.app Ψ) ≫ g₃ = g₁ ≫ Ψ.map (c.toAux.app R) :=
      (toResult A p).naturality (ε.app Ψ)
    let t : ((middle A p).obj (c.snd ⋙ Ψ) ⊞ (middle A p).obj (c.aux ⋙ Ψ)) ⊞
        mappingCone (𝟙 ((middle A p).obj (c.fst ⋙ Ψ))) ⟶
        Ψ.obj (c.snd.obj R ⊞ c.aux.obj R) :=
      biprod.desc (biprod.desc (g₂ ≫ Ψ.map biprod.inl) (g₃ ≫ Ψ.map biprod.inr)) 0
    have ht : biprod.lift (biprod.lift ((middle A p).map (δ.app Ψ))
        (-(middle A p).map (ε.app Ψ))) (-mappingCone.inr (𝟙 _)) ≫ t =
        g₁ ≫ Ψ.map (biprod.lift (c.edge.app R) (-c.toAux.app R)) := by
      rw [biprod.lift_eq (f := c.edge.app R)]
      simp [t, reassoc_of% e₁, reassoc_of% e₂, Preadditive.comp_add]
    have hz : t ≫ Ψ.map (biprod.desc (c.ofSnd.app R) (c.ofAux.app R)) =
        biprod.desc (biprod.desc (g₂ ≫ Ψ.map (c.ofSnd.app R)) (g₃ ≫ Ψ.map (c.ofAux.app R))) 0 := by
      refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) ?_ <;> simp [t, ← Functor.map_comp]
    let τ : spanShortComplex (Functor.whiskerRight δ (middle A p))
        (Functor.whiskerRight ε (middle A p)) Ψ ⟶ (c.shortComplex R).map Ψ :=
      { τ₁ := g₁
        τ₂ := t
        τ₃ := (toResult A (ConeProgram.cross c p)).app Ψ
        comm₁₂ := ht.symm
        comm₂₃ := hz.trans (cokernel.π_desc _ _ _).symm }
    let π := Ψ.map (biprod.fst : c.snd.obj R ⊞ c.aux.obj R ⟶ _)
    have : QuasiIso π := hΨ.quasiIso _ (quasiIso_biprod_fst (hac _))
    have : QuasiIso (t ≫ π) := by
      have ht₂ : t ≫ π = biprod.fst ≫ biprod.fst ≫ g₂ := by
        refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) ?_ <;>
          simp [t, π, ← Functor.map_comp]
      rw [ht₂]
      have : QuasiIso (biprod.fst :
          ((middle A p).obj (c.snd ⋙ Ψ) ⊞ (middle A p).obj (c.aux ⋙ Ψ)) ⊞
            mappingCone (𝟙 ((middle A p).obj (c.fst ⋙ Ψ))) ⟶ _) :=
        inferInstanceAs (QuasiIso (mappingCone.fstHomotopyEquiv _ _).hom)
      have := quasiIso_biprod_fst (L := (middle A p).obj (c.snd ⋙ Ψ)) hP
      infer_instance
    exact HomologicalComplex.HomologySequence.quasiIso_τ₃ τ (shortExact_spanShortComplex _ _ _)
      (hΨ.shortExact (hc _)) h₁ (quasiIso_of_comp_right t π)

/-- **The middle computes the iterated cone.** -/
theorem quasiIso_toIteratedCone : ∀ {i : I} {p : ConeProgram M i}, p.IsExact →
    ∀ {Ψ : CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ}, IsExactOnComplexes Ψ →
      QuasiIso ((toIteratedCone A p).app Ψ)
  | _, _, .start i O, Ψ, _ => inferInstanceAs (QuasiIso (𝟙 (Ψ.obj O)))
  | _, _, .step hΦ hp, Ψ, hΨ => quasiIso_toIteratedCone hp (hΦ.comp hΨ)
  | _, _, .cross (c := c) (p := p) hf hs ha hc hac hp, Ψ, hΨ => by
    let a : (middle A p).obj (c.fst ⋙ Ψ) ⟶ (iteratedCone A p).obj (c.fst ⋙ Ψ) :=
      (toIteratedCone A p).app _
    let b : (middle A p).obj (c.snd ⋙ Ψ) ⟶ (iteratedCone A p).obj (c.snd ⋙ Ψ) :=
      (toIteratedCone A p).app _
    have h₁ : QuasiIso a := quasiIso_toIteratedCone hp (hf.comp hΨ)
    have h₂ : QuasiIso b := quasiIso_toIteratedCone hp (hs.comp hΨ)
    have h₃ : QuasiIso ((toResult A p).app (c.aux ⋙ Ψ)) := quasiIso_toResult A hp (ha.comp hΨ)
    have hP : ((middle A p).obj (c.aux ⋙ Ψ)).Acyclic := fun n =>
      (exactAt_iff_of_quasiIsoAt ((toResult A p).app (c.aux ⋙ Ψ)) n).2
        (hΨ.acyclic (hac p.result) n)
    let δ := (Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.edge
    let ε := (Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.toAux
    let φ : (iteratedCone A p).obj (c.fst ⋙ Ψ) ⟶ (iteratedCone A p).obj (c.snd ⋙ Ψ) :=
      (iteratedCone A p).map (δ.app Ψ)
    have e : (middle A p).map (δ.app Ψ) ≫ b = a ≫ φ := (toIteratedCone A p).naturality (δ.app Ψ)
    let t : ((middle A p).obj (c.snd ⋙ Ψ) ⊞ (middle A p).obj (c.aux ⋙ Ψ)) ⊞
        mappingCone (𝟙 ((middle A p).obj (c.fst ⋙ Ψ))) ⟶
        (iteratedCone A p).obj (c.snd ⋙ Ψ) ⊞
          mappingCone (𝟙 ((iteratedCone A p).obj (c.fst ⋙ Ψ))) :=
      biprod.desc (biprod.desc (b ≫ biprod.inl) 0)
        (mappingCone.map _ (𝟙 _) a a (by simp) ≫ biprod.inr)
    have ht : biprod.lift (biprod.lift ((middle A p).map (δ.app Ψ))
        (-(middle A p).map (ε.app Ψ))) (-mappingCone.inr (𝟙 _)) ≫ t =
        a ≫ biprod.lift φ (-mappingCone.inr (𝟙 _)) := by
      apply biprod.hom_ext <;> simp [t, e, mappingCone.map]
    have hz : t ≫ biprod.desc (mappingCone.inr φ) (mappingCone.fromConeId φ) =
        biprod.desc (biprod.desc (b ≫ mappingCone.inr φ) 0)
          (mappingCone.map _ φ a (a ≫ φ) (id_comp _)) := by
      refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) ?_ <;>
        simp [t, mappingCone.fromConeId, ← mappingCone.map_comp]
    let τ : spanShortComplex (Functor.whiskerRight δ (middle A p))
        (Functor.whiskerRight ε (middle A p)) Ψ ⟶ mappingCone.spanShortComplex φ :=
      { τ₁ := a
        τ₂ := t
        τ₃ := (toIteratedCone A (ConeProgram.cross c p)).app Ψ
        comm₁₂ := ht.symm
        comm₂₃ := hz.trans (cokernel.π_desc _ _ _).symm }
    have : QuasiIso (biprod.fst : (iteratedCone A p).obj (c.snd ⋙ Ψ) ⊞
        mappingCone (𝟙 ((iteratedCone A p).obj (c.fst ⋙ Ψ))) ⟶ _) :=
      inferInstanceAs (QuasiIso (mappingCone.fstHomotopyEquiv _ _).hom)
    have : QuasiIso (t ≫ biprod.fst) := by
      have ht₂ : t ≫ biprod.fst = biprod.fst ≫ biprod.fst ≫ b := by
        refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) ?_ <;> simp [t]
      rw [ht₂]
      have : QuasiIso (biprod.fst :
          ((middle A p).obj (c.snd ⋙ Ψ) ⊞ (middle A p).obj (c.aux ⋙ Ψ)) ⊞
            mappingCone (𝟙 ((middle A p).obj (c.fst ⋙ Ψ))) ⟶ _) :=
        inferInstanceAs (QuasiIso (mappingCone.fstHomotopyEquiv _ _).hom)
      have := quasiIso_biprod_fst (L := (middle A p).obj (c.snd ⋙ Ψ)) hP
      infer_instance
    exact HomologicalComplex.HomologySequence.quasiIso_τ₃ τ (shortExact_spanShortComplex _ _ _)
      (mappingCone.shortExact_spanShortComplex φ) h₁ (quasiIso_of_comp_right t biprod.fst)

/-- A map of final functors that is a quasi-isomorphism at every vertex gives one of the iterated
cones. -/
theorem quasiIso_iteratedCone_map : ∀ {i : I} (p : ConeProgram M i)
    {Ψ Ψ' : CochainComplex (M i) ℤ ⥤ CochainComplex A ℤ} (α : Ψ ⟶ Ψ'),
    (∀ s, QuasiIso (α.app (p.vertex s))) → QuasiIso ((iteratedCone A p).map α)
  | _, start _ _, _, _, α, h => h ()
  | _, step Φ p, _, _, α, h => quasiIso_iteratedCone_map p (Functor.whiskerLeft Φ α) h
  | _, cross c p, _, _, α, h => by
    have h₁ : QuasiIso ((iteratedCone A p).map (Functor.whiskerLeft c.fst α)) :=
      quasiIso_iteratedCone_map p _ fun s => h (s, false)
    have h₂ : QuasiIso ((iteratedCone A p).map (Functor.whiskerLeft c.snd α)) :=
      quasiIso_iteratedCone_map p _ fun s => h (s, true)
    let β := Functor.whiskerRight ((Functor.whiskeringLeft _ _ (CochainComplex A ℤ)).map c.edge)
      (iteratedCone A p)
    exact @mappingCone.quasiIso_map _ _ _ _ _ _ _ _ _ _ _ (β.naturality α).symm h₁ h₂

end ConeProgram

end CochainComplex

end

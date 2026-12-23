/-
The edges between the layers of the two resolutions of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.EdgeLargeCrossing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FromLayers
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerGrading
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerInstanceModels
import Canon.Lemmas.Diagram.StepEdges

/-!
# The edges between the layers of the two resolutions of a crossing

Maps of the kernels of the two resolutions of a crossing give a natural map between the functors
of the two layers that keeps the shift, and so maps between the values of the words over them.
These commute with the dots above the crossing, keep the shift and keep the parts of the degrees
in the values of the states.  If the maps of the kernels have the unoriented kernels of the
crossings as cones and the kernels exchange the dots, they are edges of Khovanov's cube.

## Main definitions

* `CautisKamnitzer.rowTransformMap`, `CautisKamnitzer.layerStepEdge`, `CautisKamnitzer.layerEdge`

## Main results

* `CautisKamnitzer.layerEdge_above`, `CautisKamnitzer.layerEdge_shift`
* `CautisKamnitzer.liftMap_layerEdge_mem_stateDegreePart`
* `CautisKamnitzer.exists_hasCrossingCones`, `CautisKamnitzer.isLayerEdges_layerEdge`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open ZeroObject

namespace Diagram

namespace LayerFunctors

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  (F : LayerFunctors.{w, v, v'} K C) {σ τ : (Bool × Bool) × ℕ} {B : List LayerStep} {k : ℕ}

/-- A natural map between two layers over crossings gives one between the functors of the words
that begin with them. -/
def edgeAlong (η : F.step (.inr σ) k ⟶ F.step (.inr τ) k) (B : List LayerStep) :
    F.along (.inr σ :: B) k ⟶ F.along (.inr τ :: B) k :=
  Functor.whiskerRight η (F.along B k)

variable {F}

/-- It commutes with the dots above. -/
theorem edgeAlong_above (η : F.step (.inr σ) k ⟶ F.step (.inr τ) k) {t : ℕ} (a : ℕ)
    (ht : t ≤ B.length) (Y : C k) :
    (F.edgeAlong η B).app Y ≫ (F.dotAt (.inr τ :: B) k (t, a)).app Y =
      (F.dotAt (.inr σ :: B) k (t, a)).app Y ≫ (F.edgeAlong η B).app Y := by
  rw [F.dotAt_above _ B k a ht, F.dotAt_above _ B k a ht]
  exact (F.dotAt B k (t, a)).naturality (η.app Y)

/-- It keeps the shift if the map of the layers does. -/
theorem edgeAlong_shift (η : F.step (.inr σ) k ⟶ F.step (.inr τ) k) (Y : C k)
    (h : η.app ((F.shift k).obj Y) ≫ (F.stepShift (.inr τ) k).hom.app Y =
      (F.stepShift (.inr σ) k).hom.app Y ≫ (F.shift k).map (η.app Y)) :
    (F.edgeAlong η B).app ((F.shift k).obj Y) ≫ (F.alongShift (.inr τ :: B) k).hom.app Y =
      (F.alongShift (.inr σ :: B) k).hom.app Y ≫ (F.edgeAlong η B).app Y := by
  rw [F.alongShift_cons_app, F.alongShift_cons_app]
  show (F.along B k).map (η.app ((F.shift k).obj Y)) ≫
      (F.along B k).map ((F.stepShift (.inr τ) k).hom.app Y) ≫
        (F.alongShift B k).hom.app ((F.step (.inr τ) k).obj Y) =
    ((F.along B k).map ((F.stepShift (.inr σ) k).hom.app Y) ≫
      (F.alongShift B k).hom.app ((F.step (.inr σ) k).obj Y)) ≫ (F.along B k).map (η.app Y)
  refine (((F.along B k).map_comp_assoc _ _ _).symm.trans
    ((congrArg (fun t => (F.along B k).map t ≫ (F.alongShift B k).hom.app _) h).trans ?_))
  refine ((F.along B k).map_comp_assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun t => (F.along B k).map ((F.stepShift (.inr σ) k).hom.app Y) ≫ t)
    ((F.alongShift B k).hom.naturality (η.app Y))

end LayerFunctors

namespace StepFunctors

universe w v v' u

variable {L : Type*} {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {next : L → ℕ → ℕ} {F : StepFunctors.{w, v, v'} K C next} {I : Type*}
  {part : ∀ n, I → ∀ X : C n, Submodule K ((F.value n).obj X)} {M M' : List L} {k : ℕ}

/-- A lifted map keeps the parts if the map does. -/
theorem liftNat_mem_alongPart {e : F.along M k ⟶ F.along M' k}
    (he : ∀ i Y, ∀ v ∈ F.alongPart part M k i Y,
      (e.app Y).hom v ∈ F.alongPart part M' k i Y) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) (i : I) (X : C n),
      ∀ v ∈ F.alongPart part (A ++ M) n i X,
        ((F.liftNat e A n hA).app X).hom v ∈ F.alongPart part (A ++ M') n i X
  | [], n, hA, i, X, v, hv => by
    obtain rfl : n = k := hA
    exact he i X v hv
  | r :: A, n, hA, i, X, v, hv => liftNat_mem_alongPart he A _ hA i ((F.step r n).obj X) v hv

end StepFunctors

end Diagram

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

section Guard

variable {A B : Type*} [Category* A] [Category* B] [HasZeroObject B] {p : Prop} [Decidable p]
  {F G : p → A ⥤ B}

/-- Maps under the condition give a map of the functors that vanish otherwise. -/
def guardedFunctorMap (g : ∀ h, F h ⟶ G h) : guardedFunctor p F ⟶ guardedFunctor p G :=
  if h : p then (guardedFunctorIso h).hom ≫ g h ≫ (guardedFunctorIso h).inv
  else eqToHom ((dif_neg h : guardedFunctor p F = (Functor.const A).obj (0 : B)).trans
    (dif_neg h : guardedFunctor p G = (Functor.const A).obj (0 : B)).symm)

theorem guardedFunctorMap_eq (g : ∀ h, F h ⟶ G h) (h : p) :
    guardedFunctorMap g = (guardedFunctorIso h).hom ≫ g h ≫ (guardedFunctorIso h).inv :=
  dif_pos h

/-- It commutes with endofunctors as the maps under the condition do. -/
theorem guardedFunctorMap_comm [HasZeroMorphisms B] {S : A ⥤ A} {T : B ⥤ B}
    [T.PreservesZeroMorphisms] (g : ∀ h, F h ⟶ G h) (eF : ∀ h, S ⋙ F h ≅ F h ⋙ T)
    (eG : ∀ h, S ⋙ G h ≅ G h ⋙ T) (X : A)
    (hg : ∀ h, (g h).app (S.obj X) ≫ (eG h).hom.app X = (eF h).hom.app X ≫ T.map ((g h).app X)) :
    (guardedFunctorMap g).app (S.obj X) ≫ (guardedFunctorCommIso eG).hom.app X =
      (guardedFunctorCommIso eF).hom.app X ≫ T.map ((guardedFunctorMap g).app X) := by
  by_cases h : p
  · rw [guardedFunctorMap_eq g h, guardedFunctorCommIso_eq eG h, guardedFunctorCommIso_eq eF h]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
      Category.assoc, Functor.map_comp, Iso.inv_hom_id_app_assoc]
    rw [reassoc_of% hg h]
    simp [← Functor.map_comp]
  · refine IsZero.eq_of_tgt ?_ _ _
    have : guardedFunctor p G = (Functor.const A).obj 0 := dif_neg h
    rw [this]
    exact T.map_isZero (isZero_zero B)

end Guard

section Rows

variable {w} {n m : ℕ} {K L : ∀ (hn : n ≤ N) (hm : m ≤ N),
  DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules}

/-- Maps of kernels give maps of the transforms between rows. -/
def rowTransformMap (g : ∀ hn hm, K hn hm ⟶ L hn hm) :
    rowTransform w N n m K ⟶ rowTransform w N n m L :=
  NatTrans.pi' fun h' => guardedFunctorMap fun h =>
    letI := wordOrder n
    Functor.whiskerLeft (rowEval w N n h)
      ((fourierMukai (chartDiagram h.le 2 w) (chartDiagram h'.down.le 2 w)).map
        (g h.le h'.down.le))

/-- A component of the map of transforms between rows. -/
theorem rowTransformMap_app_comp (g : ∀ hn hm, K hn hm ⟶ L hn hm) (hn : n < N) (hm : m < N)
    (X : RowCategory w N n) :
    letI := wordOrder n
    (rowTransformMap g).app X ⟨hm⟩ ≫ (rowTransformEvalIso hn hm).hom.app X =
      (rowTransformEvalIso hn hm).hom.app X ≫
        ((fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)).map
          (g hn.le hm.le)).app (X ⟨hn⟩) := by
  show (guardedFunctorMap _).app X ≫ 𝟙 _ ≫ (guardedFunctorIso hn).hom.app X =
    (𝟙 _ ≫ (guardedFunctorIso hn).hom.app X) ≫ _
  rw [guardedFunctorMap_eq _ hn, Category.id_comp, Category.id_comp]
  simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- The map of transforms between rows keeps the shift. -/
theorem rowTransformMap_shift (g : ∀ hn hm, K hn hm ⟶ L hn hm) (X : RowCategory w N n) :
    (rowTransformMap g).app ((rowShift w N n).obj X) ≫ (rowTransformShiftIso L).hom.app X =
      (rowTransformShiftIso K).hom.app X ≫ (rowShift w N m).map ((rowTransformMap g).app X) :=
  funext fun h' => guardedFunctorMap_comm (S := rowShift w N n) (T := rowDotShift w N m h') _ _ _ X
    fun h =>
      letI := wordOrder n
      NatTrans.congr_app ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram h.le 2 w)
        (chartDiagram h'.down.le 2 w)).hom.naturality (g h.le h'.down.le)) (X ⟨h⟩)

end Rows

/-- Maps of the kernels of the two resolutions at the two heights of each crossing. -/
abbrev ResolutionMaps (N : ℕ) : Type 1 :=
  ∀ (a : ℕ) (ha₂ : a + 2 ≤ N) (b : Bool) (i : Fin (a + 1)),
    resolutionKernel w ha₂ b false i ⟶ resolutionKernel w ha₂ (!b) true i

variable {w} (δ : ResolutionMaps w N)

/-- The kernel of a layer over a crossing, on the square of its row. -/
abbrev crossingLayerKernel (w : Fin 2 → ℤ) (N : ℕ) (σ : (Bool × Bool) × ℕ) (k : ℕ) (hn hm : k ≤ N) :
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules :=
  layerKernel w N (.inr σ) k hn hm

/-- The maps of the kernels of the two layers of a crossing, zero where it does not fit. -/
def layerKernelEdge : ∀ (k i : ℕ) (b : Bool) (hn : k ≤ N) (hm : k ≤ N),
    crossingLayerKernel w N ((b, false), i) k hn hm ⟶
      crossingLayerKernel w N ((!b, true), i) k hn hm
  | 0, _, _, _, _ => 0
  | 1, _, _, _, _ => 0
  | a + 2, i, b, hn, _ =>
    if h : i < a + 1 then
      eqToHom (layerKernel_resolution w b false (Nat.le_of_lt_succ h) hn) ≫ δ a hn b ⟨i, h⟩ ≫
        eqToHom (layerKernel_resolution w (!b) true (Nat.le_of_lt_succ h) hn).symm
    else 0

theorem layerKernelEdge_eq {a i : ℕ} (b : Bool) (hi : i ≤ a) (hn : a + 2 ≤ N) :
    layerKernelEdge δ (a + 2) i b hn hn = eqToHom (layerKernel_resolution w b false hi hn) ≫
      δ a hn b ⟨i, Nat.lt_succ_of_le hi⟩ ≫
        eqToHom (layerKernel_resolution w (!b) true hi hn).symm :=
  dif_pos (Nat.lt_succ_of_le hi)

/-- The map between the layers of the two resolutions of a crossing. -/
def layerStepEdge (k i : ℕ) (b : Bool) :
    layerStepFunctor w N (.inr ((b, false), i)) k ⟶ layerStepFunctor w N (.inr ((!b, true), i)) k :=
  rowTransformMap fun hn hm => layerKernelEdge δ k i b hn hm

variable (hN : 0 < N)

/-- **The edge between the words over the two resolutions of a crossing.** -/
def layerEdge (B : List LayerStep) (k i : ℕ) (b : Bool) :
    (layerFunctors w hN).along (.inr ((b, false), i) :: B) k ⟶
      (layerFunctors w hN).along (.inr ((!b, true), i) :: B) k :=
  (layerFunctors w hN).edgeAlong (layerStepEdge δ k i b) B

/-- **The edges commute with the dots above the crossing.** -/
theorem layerEdge_above {B : List LayerStep} {k i : ℕ} {b : Bool} {t a : ℕ} (ht : t ≤ B.length)
    (Y : RowCategory w N k) :
    (layerEdge δ hN B k i b).app Y ≫
        ((layerFunctors w hN).dotAt (.inr ((!b, true), i) :: B) k (t, a)).app Y =
      ((layerFunctors w hN).dotAt (.inr ((b, false), i) :: B) k (t, a)).app Y ≫
        (layerEdge δ hN B k i b).app Y :=
  LayerFunctors.edgeAlong_above _ a ht Y

/-- **The edges keep the shift.** -/
theorem layerEdge_shift {B : List LayerStep} {k i : ℕ} {b : Bool} (Y : RowCategory w N k) :
    (layerEdge δ hN B k i b).app (((layerFunctors w hN).shift k).obj Y) ≫
        ((layerFunctors w hN).alongShift (.inr ((!b, true), i) :: B) k).hom.app Y =
      ((layerFunctors w hN).alongShift (.inr ((b, false), i) :: B) k).hom.app Y ≫
        (layerEdge δ hN B k i b).app Y :=
  LayerFunctors.edgeAlong_shift _ Y (rowTransformMap_shift _ Y)

/-- The unoriented kernels of the crossings, shifted by one, are cones of the maps. -/
def ResolutionMaps.HasCrossingCones (δ : ResolutionMaps w N) : Prop :=
  ∀ (a : ℕ) (ha₂ : a + 2 ≤ N) (b : Bool) (i : Fin (a + 1)),
    ∃ (j : resolutionKernel w ha₂ (!b) true i ⟶
        (unorientedCrossingKernel w ha₂ (crossingType false false (!b)) i)⟦(1 : ℤ)⟧)
      (p : (unorientedCrossingKernel w ha₂ (crossingType false false (!b)) i)⟦(1 : ℤ)⟧ ⟶
        (resolutionKernel w ha₂ b false i)⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk (δ a ha₂ b i) j p ∈ distTriang _

variable (w N) in
/-- There are maps with the crossings as cones. -/
theorem exists_hasCrossingCones : ∃ δ : ResolutionMaps w N, δ.HasCrossingCones := by
  have h : ∀ (a : ℕ) (ha₂ : a + 2 ≤ N) (b : Bool) (i : Fin (a + 1)),
      ∃ δ : resolutionKernel w ha₂ b false i ⟶ resolutionKernel w ha₂ (!b) true i, ∃ j p,
        Pretriangulated.Triangle.mk δ (j : _ ⟶
          (unorientedCrossingKernel w ha₂ (crossingType false false (!b)) i)⟦(1 : ℤ)⟧) p ∈
            distTriang _ := fun a ha₂ b i => by
    cases b
    · exact exists_distTriang_resolution w ha₂ false false true i
    · exact exists_distTriang_resolution w ha₂ false false false i
  choose δ j p h using h
  exact ⟨δ, fun a ha₂ b i => ⟨j a ha₂ b i, p a ha₂ b i, h a ha₂ b i⟩⟩

/-- The component of the map between the layers is the transform of the map of the kernels. -/
theorem layerStepEdge_app {m i : ℕ} (b : Bool) (hi : i < m + 1) (hm : m + 2 < N)
    (Y : RowCategory w N (m + 2)) :
    (layerStepEdge δ (m + 2) i b).app Y ⟨hm⟩ =
      (crossingStepEvalIso w hi b false hm).hom.app Y ≫
        ((selfTransform hm.le 2 w).map (δ m hm.le b ⟨i, hi⟩)).app (Y ⟨hm⟩) ≫
          (crossingStepEvalIso w hi (!b) true hm).inv.app Y := by
  let _ := wordOrder (m + 2)
  refine Eq.trans (((crossingStepEvalIso w hi (!b) true hm).app Y).eq_comp_inv.2 ?_)
    (Category.assoc _ _ _)
  have hl := layerKernel_resolution w b false (Nat.le_of_lt_succ hi) hm.le
  have hl' := layerKernel_resolution w (!b) true (Nat.le_of_lt_succ hi) hm.le
  have hk : (selfTransform hm.le 2 w).map (layerKernelEdge δ (m + 2) i b hm.le hm.le) ≫
      eqToHom (congrArg (fun K => (selfTransform hm.le 2 w).obj K) hl') =
    eqToHom (congrArg (fun K => (selfTransform hm.le 2 w).obj K) hl) ≫
      (selfTransform hm.le 2 w).map (δ m hm.le b ⟨i, hi⟩) := by
    refine Eq.trans ?_ (congrArg (fun t => t ≫ _) (eqToHom_map (selfTransform hm.le 2 w) hl))
    refine Eq.trans (congrArg (fun t => _ ≫ t) (eqToHom_map (selfTransform hm.le 2 w) hl').symm) ?_
    refine ((Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)).trans (Functor.map_comp _ _ _)
    rw [layerKernelEdge_eq δ b (Nat.le_of_lt_succ hi) hm.le]
    exact (Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t)
      ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) (eqToHom_trans _ _)).trans
        (Category.comp_id _))))
  have h := rowTransformMap_app_comp (fun hn hm => layerKernelEdge δ (m + 2) i b hn hm) hm hm Y
  show (layerStepEdge δ (m + 2) i b).app Y ⟨hm⟩ ≫ (rowTransformEvalIso hm hm).hom.app Y ≫
      (eqToHom (congrArg (fun K => (selfTransform hm.le 2 w).obj K) hl')).app (Y ⟨hm⟩) =
    ((rowTransformEvalIso hm hm).hom.app Y ≫
      (eqToHom (congrArg (fun K => (selfTransform hm.le 2 w).obj K) hl)).app (Y ⟨hm⟩)) ≫
        ((selfTransform hm.le 2 w).map (δ m hm.le b ⟨i, hi⟩)).app (Y ⟨hm⟩)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (fun t => t ≫ _) h) ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun t => _ ≫ t) (NatTrans.congr_app hk (Y ⟨hm⟩))

/-- **The edges from maps with the crossings as cones are edges of Khovanov's cube.** -/
theorem isLayerEdges_layerEdge (hδ : δ.HasCrossingCones) (hE : HasDotExchanges w N)
    (hZ : HasCrossingExchanges w N) :
    StateLayers.IsLayerEdges (layerFunctors w hN) (boundedRows w N) (layerEdge δ hN) where
  good s n Y hY h' := good_layerStep w s n Y hY h'
  above _ ht Y := layerEdge_above δ hN ht Y
  shift _ Y := layerEdge_shift δ hN Y
  large {B k i b} hp := by
    have hk : i + 2 ≤ k := hp.1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    exact exists_large_crossingEdge hN hE hZ (show i < m + 1 by omega)
      (fun hm => δ m hm.le b ⟨i, by omega⟩) (fun hm => hδ m hm.le b _)
      (layerEdge δ hN B (m + 2) i b)
      fun Y => ⟨(layerStepEdge δ (m + 2) i b).app Y,
        fun hm => layerStepEdge_app δ b (by omega) hm Y, rfl⟩

open StateLayers FlatResolution Layered Sliced FoamCat in
/-- **The lifted edges keep the degrees.** -/
theorem liftMap_layerEdge_mem_stateDegreePart {D : TangleDiagram [] []} {X : RowCategory w N 0}
    {st st' : (toPD D.toSliced).State} {A B : List LayerStep} {k i : ℕ} {b : Bool}
    (hW : stateWord D.1 (stateBit st) = A ++ .inr ((b, false), i) :: B)
    (hW' : stateWord D.1 (stateBit st') = A ++ .inr ((!b, true), i) :: B)
    (hA : lastRow afterLayer A 0 = k) (q : ℤ) (v : stateSpace (layerFunctors w hN) D X st)
    (hv : v ∈ stateDegreePart w hN D X st q) :
    StepFunctors.liftMap (layerEdge δ hN B k i b) A hW hW' hA X v ∈
      stateDegreePart w hN D X st' q := by
  unfold stateDegreePart stateSpace at *
  revert v
  generalize hU : stateWord D.1 (stateBit st) = U at hW
  generalize hU' : stateWord D.1 (stateBit st') = U' at hW'
  subst hW hW'
  intro v hv
  rw [StepFunctors.liftMap_self]
  exact StepFunctors.liftNat_mem_alongPart (fun q Y v hv =>
    StepFunctors.map_mem_alongPart (map_mem_rowPart hN) B k q
      ((layerStepEdge δ k i b).app Y) v hv) A 0 hA q X v hv

end CautisKamnitzer

end

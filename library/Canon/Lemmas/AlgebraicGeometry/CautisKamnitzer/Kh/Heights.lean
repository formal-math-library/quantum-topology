/-
The heights of the cohomology of the unoriented kernel of a diagram without ends.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FlatValues
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingTriangles

/-!
# The heights of the cohomology of the unoriented kernel

The kernel of a crossing, forgetting directions, is an extension of the diagonal and of a cap after
its cup, one of the two twisted down by one.  The kernels of flat words without ends lie in the
bidegrees with `i = j`, so the unoriented kernel of a diagram with `c` crossings lies in those with
`0 ≤ i - j ≤ c`.

## Main results

* `CautisKamnitzer.inHeights_unorientedKernel`
* `CautisKamnitzer.subsingleton_bigradedCohomology_unorientedKernel_of_lt`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open Diagram Diagram.Layered

open ZeroObject

noncomputable section

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The cohomology lies in the bidegrees of height `i - j` from `a` to `b`. -/
def InHeights (a b : ℤ)
    (K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules) : Prop :=
  ∀ i j : ℤ, i - j < a ∨ b < i - j → IsZero ((pointValue w N i j).obj K)

variable {w} in
theorem InHeights.of_iso {a b : ℤ} {K K' : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules}
    (h : InHeights w a b K) (e : K ≅ K') : InHeights w a b K' :=
  fun i j hij => (h i j hij).of_iso ((pointValue w N i j).mapIso e).symm

variable {w} in
/-- A shift and a twist lower the heights by their sum. -/
theorem InHeights.shiftTwist {a b a' b' : ℤ} {K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules}
    (h : InHeights w a b K) (s t : ℤ) (ha : a' + s + t ≤ a) (hb : b ≤ b' + s + t) :
    InHeights w a' b' ((GradedRingDiagram.shiftTwist _ s t).obj K) := fun i j hij => by
  obtain ⟨e⟩ := nonempty_bigradedCohomology_shiftTwist w K s t i j
  exact (h (i + s) (j - t) (by omega)).of_iso e.toModuleIso

variable {w} in
/-- The middle of a triangle lies where both ends lie. -/
theorem InHeights.of_distTriang {a b : ℤ} {T : Triangle (DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules)}
    (hT : T ∈ distTriang _) (h₁ : InHeights w a b T.obj₁) (h₃ : InHeights w a b T.obj₃) :
    InHeights w a b T.obj₂ := fun i j hij => by
  let E : ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules ⥤
      ModuleCat.{0} ℂ := ObjectProperty.ι _ ⋙ (evaluation _ _).obj (weightSite w N j)
  exact ((DerivedCategory.HomologySequence.exact₂ T hT i).map E).isZero_X₂
    ((h₁ i j hij).eq_of_src _ _) ((h₃ i j hij).eq_of_tgt _ _)

/-- Wherever the flat words on the top of `K` give heights zero, `K` gives heights up to `c`. -/
def HasHeights (c : ℤ) {b : ℕ} (hb : b ≤ N)
    (K : DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hb 2 w)).Modules) :
    Prop :=
  isBoundedCoherent _ K ∧
    ∀ (F : DerivedCategory
          ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hb 2 w)).Modules ⥤
        DerivedCategory
          ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules)
      [F.CommShift ℤ] [F.IsTriangulated],
      (∀ s t Y, Nonempty (F.obj ((shiftTwist _ s t).obj Y) ≅ (shiftTwist _ s t).obj (F.obj Y))) →
      (∀ W, FlatWord.IsPath b W 0 → Fits N b W → InHeights w 0 0 (F.obj (flatKernel w W b hb))) →
        InHeights w 0 c (F.obj K)

/-- Nothing has all heights. -/
theorem hasHeights_zero (c : ℤ) {b : ℕ} (hb : b ≤ N) : HasHeights w c hb 0 :=
  ⟨(isBoundedCoherent _).prop_of_isZero (isZero_zero _),
    fun F _ _ _ _ i j _ => (pointValue w N i j).map_isZero (F.map_isZero (isZero_zero _))⟩

variable {w} in
/-- A step of a flat word keeps the heights. -/
theorem HasHeights.step {c : ℤ} {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {K : DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram ha 2 w)).Modules}
    (h : HasHeights w c ha K)
    (Q : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (hQ : isBoundedCoherent _ Q) (s : Bool × ℕ)
    (hpath : ∀ W, FlatWord.IsPath a W 0 → FlatWord.IsPath b (s :: W) 0)
    (hfit : ∀ W, Fits N a W → Fits N b (s :: W))
    (hflat : ∀ W, flatKernel w (s :: W) b hb = kernelComp Q (flatKernel w W a ha)) :
    HasHeights w c hb (kernelComp Q K) := by
  let _ := wordOrder a
  refine ⟨isBoundedCoherent_convolution ha 2 w
    (isPolynomialLocalization_chartDiagram _ 2 w) (isPolynomialLocalization_chartDiagram hb 2 w)
    hQ h.1, fun F _ _ hF hW => ?_⟩
  refine h.2 ((kernelConvolution _ _ _ 2 w).obj Q ⋙ F) (fun u t Y => ?_) fun W hp hf => ?_
  · obtain ⟨e⟩ := hF u t (kernelComp Q Y)
    exact ⟨F.mapIso (kernelShiftTwistRightIso _ _ _ 2 w u t Q Y) ≪≫ e⟩
  · have := hW _ (hpath W hp) (hfit W hf)
    rw [hflat W] at this
    exact this

variable {w} in
/-- A cap keeps the heights. -/
theorem HasHeights.cap {c : ℤ} {k : ℕ} {hk : k ≤ N}
    {K : DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hk 2 w)).Modules}
    (h : HasHeights w c hk K) (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)) :
    HasHeights w c hk₂ (kernelComp (capKernel w hk hk₂ i) K) :=
  h.step _ (isBoundedCoherent_capKernel w hk hk₂ i) (true, i.val)
    (fun W hW => ⟨by omega, hW⟩) (fun W hW => ⟨hk₂, hW⟩)
    fun W => flatKernel_true w W hk hk₂ i.2

variable {w} in
/-- A cup keeps the heights. -/
theorem HasHeights.cup {c : ℤ} {k : ℕ} {hk₂ : k + 2 ≤ N}
    {K : DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hk₂ 2 w)).Modules}
    (h : HasHeights w c hk₂ K) (hk : k ≤ N) (i : Fin (k + 1)) :
    HasHeights w c hk (kernelComp (cupKernel w hk₂ hk i) K) :=
  h.step _ (isBoundedCoherent_cupKernel w hk₂ hk i) (false, i.val)
    (fun W hW => ⟨by omega, hW⟩) (fun W hW => ⟨hk, hW⟩)
    fun W => flatKernel_false w W hk hk₂ i.2

/-- A cap after its cup is the component of the crossing over the cap, twisted up. -/
theorem nonempty_capKernel_cupKernel_iso {k : ℕ} (hk : k ≤ N) (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)) :
    Nonempty (kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i) ≅
      (shiftTwist _ 0 1).obj (inDegreeZero hk₂ 2 w (capComponentSheaf hk₂ 2 w i))) := by
  obtain ⟨e⟩ := nonempty_capObject_conv_cupObject hk₂ hk 2 w i
  exact ⟨((kernelConvolution _ _ _ 2 w).obj _).mapIso ((shiftTwistZeroIso _).app _).symm ≪≫
    kernelCompCapCupIso w hk₂ hk i (s := 0) (m := 0) (k := 1) (by omega) ≪≫
    (shiftTwist _ 0 1).mapIso (e ≪≫ (shiftTwistZeroIso _).app _)⟩

variable {w} in
/-- **A crossing adds at most one to the heights.** -/
theorem HasHeights.crossing {c : ℕ} {k : ℕ} {hk₂ : k + 2 ≤ N}
    {K : DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hk₂ 2 w)).Modules}
    (h : HasHeights w c hk₂ K) (l : Fin 4) (i : Fin (k + 1)) :
    HasHeights w (c + 1) hk₂ (kernelComp (unorientedCrossingKernel w hk₂ l i) K) := by
  have hk : k ≤ N := by omega
  let X := (chartDiagram hk₂ 2 w).prod (chartDiagram hk₂ 2 w)
  let _ := wordOrder (k + 2)
  have hT : isBoundedCoherent _ (unorientedCrossingKernel w hk₂ l i) := by
    fin_cases l
    exacts [isBoundedCoherent_shiftedSheaf (isCoherent_crossingSheaf _ _ _ i) _ _,
      isBoundedCoherent_shiftedSheaf (isCoherent_twistedCrossingSheaf _ _ _ i) _ _,
      isBoundedCoherent_shiftedSheaf (isCoherent_crossingSheaf _ _ _ i) _ _,
      isBoundedCoherent_shiftedSheaf (isCoherent_twistedCrossingSheaf _ _ _ i) _ _]
  refine ⟨isBoundedCoherent_convolution hk₂ 2 w (isPolynomialLocalization_chartDiagram _ 2 w)
    (isPolynomialLocalization_chartDiagram hk₂ 2 w) hT h.1, fun F _ _ hF hW => ?_⟩
  let G := (kernelConvolution (Nat.zero_le N) hk₂ hk₂ 2 w).flip.obj K ⋙ F
  have hG (s t : ℤ) (Y : DerivedCategory X.Modules) :
      Nonempty (G.obj ((X.shiftTwist s t).obj Y) ≅ (shiftTwist _ s t).obj (G.obj Y)) := by
    obtain ⟨e⟩ := hF s t (kernelComp Y K)
    exact ⟨F.mapIso (kernelShiftTwistLeftIso _ _ _ 2 w s t Y K) ≪≫ e⟩
  have hD : InHeights w 0 c (G.obj (inDegreeZero hk₂ 2 w (diagonalSheaf hk₂ 2 w))) := by
    obtain ⟨u⟩ := nonempty_kernelComp_diagonalSheaf_left hk₂ 2 w K h.1
    exact (h.2 F hF hW).of_iso (F.mapIso u).symm
  have hQ : InHeights w 0 c
      (G.obj (kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i))) := by
    obtain ⟨a⟩ := nonempty_kernelComp_assoc (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i) K
    exact (((h.cup hk i).cap hk₂ i).2 F hF hW).of_iso (F.mapIso a).symm
  obtain ⟨q⟩ := nonempty_capKernel_cupKernel_iso w hk hk₂ i
  -- the crossing sheaf and the twisted crossing sheaf
  have h₀ : InHeights w 0 (c + 1) (G.obj (shiftedSheaf (crossingSheaf 2 w hk₂ i) 0 0)) := by
    obtain ⟨j, p, δ, hd⟩ := exists_distTriang_crossing hk₂ 2 w i
    let q' : inDegreeZero hk₂ 2 w (capComponentSheaf hk₂ 2 w i) ≅ (X.shiftTwist 0 (-1)).obj
        (kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i)) :=
      ((shiftTwistZeroIso X).app _).symm ≪≫
        ((shiftTwistAddIso X (add_zero 0) (add_neg_cancel 1)).app _).symm ≪≫
        (X.shiftTwist 0 (-1)).mapIso q.symm
    obtain ⟨e⟩ := hG 0 (-1) (kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i))
    refine (InHeights.of_distTriang (G.map_distinguished _ hd)
      (((hQ.shiftTwist (a' := 0) (b' := c + 1) 0 (-1) ?_ ?_).of_iso e.symm).of_iso (G.mapIso q').symm)
      (fun i' j' hij => hD i' j' (by omega))).of_iso
        (G.mapIso ((derivedTwistZeroIso X).app _).symm)
    all_goals omega
  have h₁ : InHeights w 0 (c + 1) (G.obj (shiftedSheaf (twistedCrossingSheaf 2 w hk₂ i) 0 1)) := by
    obtain ⟨ι, π, δ, hd⟩ := exists_distTriang_twistedCrossing hk₂ 2 w i
    let Φ := X.derivedTwist (-1)
    let e₁ : Φ.obj (inDegreeZero hk₂ 2 w (diagonalSheaf hk₂ 2 w)) ≅
        (X.shiftTwist 0 (-1)).obj (inDegreeZero hk₂ 2 w (diagonalSheaf hk₂ 2 w)) :=
      Φ.mapIso ((shiftFunctorZero _ ℤ).app _).symm
    let e₃ : Φ.obj (inDegreeZero hk₂ 2 w (normalisedCapComponent hk₂ 2 w i)) ≅
        kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i) :=
      Φ.mapIso ((derivedTwistSingleIso X 2 0).app _).symm ≪≫
        (derivedTwistAddIso X (show (2 : ℤ) + -1 = 1 by rfl)).app _ ≪≫
        (X.derivedTwist 1).mapIso ((shiftFunctorZero _ ℤ).app _).symm ≪≫ q.symm
    let e₂ : Φ.obj (inDegreeZero hk₂ 2 w (normalisedTwistedCrossing hk₂ 2 w i)) ≅
        shiftedSheaf (twistedCrossingSheaf 2 w hk₂ i) 0 1 :=
      Φ.mapIso ((derivedTwistSingleIso X 2 0).app _).symm ≪≫
        (derivedTwistAddIso X (show (2 : ℤ) + -1 = 1 by rfl)).app _
    obtain ⟨e⟩ := hG 0 (-1) (inDegreeZero hk₂ 2 w (diagonalSheaf hk₂ 2 w))
    refine (InHeights.of_distTriang (G.map_distinguished _ (Φ.map_distinguished _ hd))
      (((hD.shiftTwist (a' := 0) (b' := c + 1) 0 (-1) ?_ ?_).of_iso e.symm).of_iso (G.mapIso e₁).symm)
      (fun i' j' hij => ((hQ.of_iso (G.mapIso e₃).symm) i' j' (by omega)))).of_iso (G.mapIso e₂)
    all_goals omega
  fin_cases l
  exacts [h₀, h₁, h₀, h₁]

/-- The values on diagrams of `b` ends below and none above. -/
abbrev Valued (b : ℕ) : Type _ :=
  ∀ (ha : 0 ≤ N) (hb : b ≤ N),
    DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules

/-- Renaming the number of ends keeps the heights. -/
theorem hasHeights_cast {c : ℤ} {b b' : ℕ} (e : b = b') {x : Valued w (N := N) b}
    (h : ∀ hb, HasHeights w c hb (x (Nat.zero_le N) hb)) (hb' : b' ≤ N) :
    HasHeights w c hb' ((cast (congrArg (Valued w (N := N)) e) x) (Nat.zero_le N) hb') := by
  subst e
  exact h hb'

/-- A value that adds at most `δ` to the heights. -/
abbrev AddsHeight (δ : ℕ) {a b : ℕ}
    (y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) : Prop :=
  ∀ ha hb (c : ℕ) (K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram ha 2 w)).Modules),
    HasHeights w c ha K → HasHeights w ((c + δ : ℕ) : ℤ) hb (kernelComp (y ha hb) K)

/-- Renaming the numbers of ends keeps the height that a value adds. -/
theorem addsHeight_cast {δ a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (h : AddsHeight w δ y) :
    AddsHeight w δ
      (cast (congrArg₂ (fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
        DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) ha hb) y) := by
  subst ha hb
  exact h

/-- **The unoriented values of layers have heights up to the number of their crossings.** -/
theorem hasHeights_layersKernel : ∀ (u : List Bool) (ls : List TangleLayer)
    (h : IsTanglePath u ls []) (hb : u.length ≤ N),
    HasHeights w (FlatResolution.crossings ls) hb
      (layersKernel w (fun l _ ha₂ i => unorientedCrossingKernel (N := N) w ha₂ l i) u ls [] h
        (Nat.zero_le N) hb)
  | u, [], h, hb => by
    obtain rfl : u = [] := h
    refine ⟨isBoundedCoherent_singleFunctor (isCoherent_diagonalSheaf _ 2 w) 0,
      fun F _ _ _ hW => ?_⟩
    exact hW [] rfl (Nat.zero_le N)
  | _, l :: ls, h, hb => by
    simp only [layersKernel, TangleDiagram.pathValue]
    refine hasHeights_cast w (congrArg List.length h.1).symm (fun hc => ?_) hb
    by_cases hm : (l.cod opposite PEmpty.elim).length ≤ N
    · simp only [dif_pos hm]
      have hl : AddsHeight w (FlatResolution.crossings [l])
          (TangleDiagram.layerValue (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
              DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
            (fun _ i ha ha₂ => capKernel w ha ha₂ i) (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
            (fun l a i ha₂ _ => unorientedCrossingKernel w ha₂ l i) l) := by
        obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
        · exact f.elim
        · rw [TangleDiagram.layerValue]
          exact addsHeight_cast w (TangleDiagram.length_append_nil p q).symm
            (TangleDiagram.length_append_pair p q (opposite x) x).symm
            fun ha hb c K hK => hK.cap hb _
        · rw [TangleDiagram.layerValue]
          exact addsHeight_cast w (TangleDiagram.length_append_pair p q x (opposite x)).symm
            (TangleDiagram.length_append_nil p q).symm fun ha hb c K hK => hK.cup hb _
        · rw [TangleDiagram.layerValue]
          exact addsHeight_cast w (TangleDiagram.length_append_pair p q y x).symm
            (TangleDiagram.length_append_pair p q x y).symm fun ha hb c K hK => hK.crossing _ _
      rw [show FlatResolution.crossings (l :: ls) =
        FlatResolution.crossings ls + FlatResolution.crossings [l] from by
          simp [FlatResolution.crossings, List.countP_cons]]
      exact hl hm hc _ _ (hasHeights_layersKernel _ ls h.2 hm)
    · simp only [dif_neg hm]
      exact hasHeights_zero w _ hc

/-- **The cohomology of the unoriented kernel of a diagram without ends lies in the heights from
zero to the number of crossings.** -/
theorem inHeights_unorientedKernel (D : TangleDiagram [] []) (N : ℕ) :
    InHeights w 0 (FlatResolution.crossings D.1)
      (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) := by
  refine (hasHeights_layersKernel (N := N) w [] D.1 D.2 (Nat.zero_le N)).2 (𝟭 _)
    (fun _ _ _ => ⟨Iso.refl _⟩) fun W hW hfit i j hij => ?_
  obtain ⟨hF, hr⟩ := finrank_bigradedCohomology_flatKernel w hW hfit i j
  rw [shiftCount_eq_zero_of_ne _ (by omega)] at hr
  have := Module.finrank_zero_iff.1 hr
  exact ModuleCat.isZero_of_subsingleton (bigradedCohomology w (flatKernel w W 0 _) i j)

/-- **Nothing of the unoriented kernel is in negative height.** -/
theorem subsingleton_bigradedCohomology_unorientedKernel_of_lt (D : TangleDiagram [] []) (N : ℕ)
    {i j : ℤ} (h : i < j) :
    Subsingleton (bigradedCohomology w
      (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j) :=
  ModuleCat.subsingleton_of_isZero (inHeights_unorientedKernel w D N i j (Or.inl (by omega)))

end CautisKamnitzer

end

/-
The cohomology of the kernel of a flat word without ends.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FlatResolution
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FlatKernel
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Unoriented
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.TransformComposite
import Canon.Lemmas.Diagram.FlatDimension
import Canon.Lemmas.Diagram.FlatDots

/-!
# The cohomology of the kernel of a flat word without ends

By exchanges and zigzags a flat word without ends becomes one made of bubbles, and each bubble
adds a copy shifted by `(1, 1)` and one shifted by `(-1, -1)`.  Both lie on the diagonal, so the
connecting maps vanish, and the dimension in the bidegree `(i, j)` counts the choices of `±(1, 1)`
on the circles of the word with total `(i, j)`.  This needs no more points on a line than the word
has, so it applies to the resolutions of a diagram in blocks of the width of the diagram.

## Main results

* `CautisKamnitzer.finrank_bigradedCohomology_flatKernel`
* `CautisKamnitzer.finrank_bigradedCohomology_flatKernel_flatWord`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open Diagram Diagram.Layered Diagram.FlatWord

noncomputable section

namespace CautisKamnitzer

/-- No line of a word from `k` strands has more than `N` points. -/
def Fits (N : ℕ) : ℕ → List (Bool × ℕ) → Prop
  | k, [] => k ≤ N
  | k, (true, _) :: W => k ≤ N ∧ Fits N (k - 2) W
  | k, (false, _) :: W => k ≤ N ∧ Fits N (k + 2) W

theorem Fits.le {N : ℕ} : ∀ {W : List (Bool × ℕ)} {k : ℕ}, Fits N k W → k ≤ N
  | [], _, h => h
  | (true, _) :: _, _, h => h.1
  | (false, _) :: _, _, h => h.1

/-- A composed word fits if both parts do. -/
theorem fits_append {N : ℕ} : ∀ {A C : List (Bool × ℕ)} {k m : ℕ}, FlatWord.IsPath k A m →
    (Fits N k (A ++ C) ↔ Fits N k A ∧ Fits N m C)
  | [], C, k, m, h => by
    obtain rfl : k = m := h
    simp only [List.nil_append, Fits]
    exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩
  | (true, _) :: A, C, k, m, h => by
    simp only [List.cons_append, Fits, fits_append h.2, and_assoc]
  | (false, _) :: A, C, k, m, h => by
    simp only [List.cons_append, Fits, fits_append h.2, and_assoc]

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The functor that reads the cohomology of the point in one bidegree. -/
abbrev pointValue (N : ℕ) (i j : ℤ) :
    DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod
      (chartDiagram (Nat.zero_le N) 2 w)).Modules ⥤ ModuleCat.{0} ℂ :=
  DerivedCategory.homologyFunctor _ i ⋙ ObjectProperty.ι _ ⋙
    (evaluation _ _).obj (weightSite w N j)

/-- A bigraded space has the dimensions `d`. -/
abbrev HasDimensions
    (K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules)
    (d : ℤ × ℤ → ℕ) : Prop :=
  ∀ i j, Module.Finite ℂ (bigradedCohomology w K i j) ∧
    Module.finrank ℂ (bigradedCohomology w K i j) = d (i, j)

variable {w}

/-- Dimensions are kept by isomorphisms. -/
theorem HasDimensions.of_iso {K K' : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules}
    {d : ℤ × ℤ → ℕ} (h : HasDimensions w K d) (e : Nonempty (K ≅ K')) : HasDimensions w K' d :=
  fun i j => by
    obtain ⟨e⟩ := e
    have := (h i j).1
    let f : bigradedCohomology w K i j ≃ₗ[ℂ] bigradedCohomology w K' i j :=
      ((pointValue w N i j).mapIso e).toLinearEquiv
    exact ⟨Module.Finite.equiv f, f.finrank_eq.symm.trans (h i j).2⟩

/-- A shift and a twist move the dimensions. -/
theorem HasDimensions.shiftTwist {K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules}
    {d : ℤ × ℤ → ℕ} (h : HasDimensions w K d) (s t : ℤ) :
    HasDimensions w ((GradedRingDiagram.shiftTwist _ s t).obj K)
      fun p => d (p.1 + s, p.2 - t) := fun i j => by
  obtain ⟨e⟩ := nonempty_bigradedCohomology_shiftTwist w K s t i j
  have := (h (i + s) (j - t)).1
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (h (i + s) (j - t)).2⟩

/-- **Extensions of shifted copies of a space on the diagonal add dimensions.** -/
theorem IsBubbleExtension.hasDimensions {K Y : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules}
    {d : ℤ × ℤ → ℕ} (h : IsBubbleExtension K Y) (hd : HasDimensions w Y d)
    (hdiag : ∀ i j, i ≠ j → d (i, j) = 0) :
    HasDimensions w K fun p => d (p.1 + 1, p.2 + 1) + d (p.1 - 1, p.2 - 1) := by
  obtain ⟨T, hT, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  have h₁ := (hd.shiftTwist 1 (-1)).of_iso ⟨a.symm⟩
  have h₃ := (hd.shiftTwist (-1) 1).of_iso ⟨c.symm⟩
  suffices h₂ : HasDimensions w T.obj₂ fun p => d (p.1 + 1, p.2 + 1) + d (p.1 - 1, p.2 - 1) from
    h₂.of_iso ⟨b⟩
  intro i j
  let E : ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules ⥤ ModuleCat.{0} ℂ :=
    ObjectProperty.ι _ ⋙ (evaluation _ _).obj (weightSite w N j)
  have e₁ := (DerivedCategory.HomologySequence.exact₁ T hT (i - 1) i (by omega)).map E
  have e₂ := (DerivedCategory.HomologySequence.exact₂ T hT i).map E
  have e₃ := (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1) rfl).map E
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at e₁ e₂ e₃
  let f := (E.map ((DerivedCategory.homologyFunctor _ i).map T.mor₁)).hom
  let g := (E.map ((DerivedCategory.homologyFunctor _ i).map T.mor₂)).hom
  obtain ⟨hF₁, hr₁⟩ := h₁ i j
  obtain ⟨hF₃, hr₃⟩ := h₃ i j
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hr₁ hr₃
  have zero {V : ModuleCat.{0} ℂ} [Module.Finite ℂ V] (hV : Module.finrank ℂ V = 0) :
      ∀ v : V, v = 0 := fun v => @Subsingleton.elim V (Module.finrank_zero_iff.1 hV) _ _
  have hex : Function.Exact f g := e₂
  have hf : Function.Injective f := by
    obtain ⟨hF, hr⟩ := h₃ (i - 1) j
    simp only at hr
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag _ _ (by omega)] at hr
      have := zero (V := bigradedCohomology w T.obj₃ (i - 1) i) hr
      refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := (e₁ x).1 hx
      exact (congrArg _ (this y)).trans (map_zero _)
    · rw [hdiag _ _ (by omega)] at hr₁
      exact fun x y _ => (zero (V := bigradedCohomology w T.obj₁ i j) hr₁ x).trans
        (zero (V := bigradedCohomology w T.obj₁ i j) hr₁ y).symm
  have hg : Function.Surjective g := by
    obtain ⟨hF, hr⟩ := h₁ (i + 1) j
    simp only at hr
    rcases eq_or_ne i j with rfl | hij
    · rw [hdiag _ _ (by omega)] at hr
      exact fun x => (e₃ x).1 (zero (V := bigradedCohomology w T.obj₁ (i + 1) i) hr _)
    · rw [hdiag _ _ (by omega)] at hr₃
      exact fun x => ⟨0, (map_zero g).trans
        (zero (V := bigradedCohomology w T.obj₃ i j) hr₃ x).symm⟩
  have : Module.Finite ℂ (E.obj ((DerivedCategory.homologyFunctor _ i).obj T.obj₁)) := hF₁
  have : Module.Finite ℂ (E.obj ((DerivedCategory.homologyFunctor _ i).obj T.obj₃)) := hF₃
  have : Module.Finite ℂ (E.obj ((DerivedCategory.homologyFunctor _ i).obj T.obj₂)) :=
    Module.Finite.of_exact hex hg
  refine ⟨this, ?_⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hg, finrank_top, hex.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hf] at hrk
  exact hrk.symm.trans ((congrArg₂ (· + ·) hr₃ hr₁).trans (add_comm _ _))

/-- The dimensions of the empty word. -/
theorem hasDimensions_flatKernel_nil :
    HasDimensions w (flatKernel w [] 0 (Nat.zero_le N))
      (shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) 0) := fun i j => by
  rw [shiftCount_zero]
  let Z := (chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)
  let D : Z.Modules := diagonalSheaf (Nat.zero_le N) 2 w
  let E : ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules ⥤ ModuleCat.{0} ℂ :=
    ObjectProperty.ι _ ⋙ (evaluation _ _).obj (weightSite w N j)
  obtain ⟨e⟩ := DerivedCategory.nonempty_homology_singleFunctor_iso D 0 i
  by_cases hi : i = 0
  · subst hi
    let f : bigradedCohomology w (flatKernel w [] 0 (Nat.zero_le N)) 0 j ≃ₗ[ℂ]
        D.obj.obj (weightSite w N j) :=
      (E.mapIso (e ≪≫ HomologicalComplex.singleObjHomologySelfIso _ 0 D)).toLinearEquiv
    obtain ⟨h, hr⟩ := finrank_diagonalSheaf_point N 2 w (weightSite w N j)
    refine ⟨Module.Finite.equiv f.symm, f.finrank_eq.trans (hr.trans ?_)⟩
    simp [Prod.ext_iff]
  · have hz : IsZero (E.obj ((DerivedCategory.homologyFunctor _ i).obj
        ((DerivedCategory.singleFunctor _ 0).obj D))) :=
      E.map_isZero (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)).of_iso e)
    have := ModuleCat.subsingleton_of_isZero hz
    have : Subsingleton (bigradedCohomology w (flatKernel w [] 0 (Nat.zero_le N)) i j) := this
    refine ⟨inferInstance, Module.finrank_zero_of_subsingleton.trans ?_⟩
    simp [Prod.ext_iff, hi]

/-- The dimensions of a flat word lie on the diagonal. -/
theorem shiftCount_eq_zero_of_ne (m : ℕ) {i j : ℤ} (h : i ≠ j) :
    shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) m (i, j) = 0 :=
  shiftCount_eq_zero_of_notMem (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ).ker
    (by simp) (by simp) (by simp [sub_eq_zero, h])

variable (w)

/-- **The cohomology of a flat word without ends counts the choices on its circles.** -/
theorem finrank_bigradedCohomology_flatKernel {W : List (Bool × ℕ)} (hW : FlatWord.IsPath 0 W 0)
    (hN : Fits N 0 W) :
    HasDimensions w (flatKernel w W 0 (Nat.zero_le N))
      (shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) (numCircles W)) := by
  revert hN
  refine induction_on_closed (P := fun W => Fits N 0 W →
    HasDimensions w (flatKernel w W 0 (Nat.zero_le N))
      (shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) (numCircles W)))
    (fun _ => by rw [numCircles_nil]; exact hasDimensions_flatKernel_nil)
    (fun A C i j h hV => ⟨fun hji h' hfit => ?_, fun hij h' hfit => ?_⟩)
    (fun A C j h hV => ⟨fun h' hfit => ?_, fun h' hfit => ?_⟩)
    (fun A C j h hV h' hfit => ?_) hW
  · obtain ⟨m, hA, hold⟩ := isPath_append.1 h
    obtain ⟨hfA, hfit⟩ := (fits_append hA).1 hfit
    simp only [List.cons_append, List.nil_append, FlatWord.IsPath, Fits] at hold hfit
    have hfC : Fits N m C := by simpa using hfit.2.2
    rw [(numCircles_exchange A C i j h).1 hji]
    refine (hV ((fits_append hA).2 ⟨hfA, ?_⟩)).of_iso
      (nonempty_flatKernel_append_iso w A 0 _ fun m' hm' hA' => ?_)
    · simp only [List.cons_append, List.nil_append, Fits]
      rw [show m - 2 + 2 = m by omega]
      exact ⟨hfit.1, by omega, hfC⟩
    · obtain rfl := hA'.right_unique hA
      obtain ⟨e⟩ := nonempty_flatKernel_exchange_left w C hm' hfit.2.1 hji hold.1
      exact ⟨e.symm⟩
  · obtain ⟨m, hA, hold⟩ := isPath_append.1 h
    obtain ⟨hfA, hfit⟩ := (fits_append hA).1 hfit
    simp only [List.cons_append, List.nil_append, FlatWord.IsPath, Fits] at hold hfit
    have hfC : Fits N m C := by simpa using hfit.2.2
    rw [(numCircles_exchange A C i j h).2 hij]
    refine (hV ((fits_append hA).2 ⟨hfA, ?_⟩)).of_iso
      (nonempty_flatKernel_append_iso w A 0 _ fun m' hm' hA' => ?_)
    · simp only [List.cons_append, List.nil_append, Fits]
      rw [show m - 2 + 2 = m by omega]
      exact ⟨hfit.1, by omega, hfC⟩
    · obtain rfl := hA'.right_unique hA
      obtain ⟨e⟩ := nonempty_flatKernel_exchange_right w C hm' hfit.2.1 hij
        (by have := hold.2.1; omega)
      exact ⟨e.symm⟩
  · obtain ⟨m, hA, hnew⟩ := isPath_append.1 h'
    obtain ⟨hfA, hfit⟩ := (fits_append hA).1 hfit
    simp only [List.cons_append, List.nil_append, FlatWord.IsPath, Fits] at hnew hfit
    have hfC : Fits N m C := by simpa using hfit.2.2
    rw [(numCircles_zigzag A C j).1 h']
    refine (hV ((fits_append hA).2 ⟨hfA, hfC⟩)).of_iso
      (nonempty_flatKernel_append_iso w A 0 _ fun m' hm' hA' => ?_)
    obtain rfl := hA'.right_unique hA
    obtain ⟨e⟩ := (nonempty_flatKernel_zigzag w C hm' hfit.2.1
      (by have := hnew.2.1; omega : j < m')).1
    exact ⟨e.symm⟩
  · obtain ⟨m, hA, hnew⟩ := isPath_append.1 h'
    obtain ⟨hfA, hfit⟩ := (fits_append hA).1 hfit
    simp only [List.cons_append, List.nil_append, FlatWord.IsPath, Fits] at hnew hfit
    have hfC : Fits N m C := by simpa using hfit.2.2
    rw [(numCircles_zigzag A C j).2 h']
    refine (hV ((fits_append hA).2 ⟨hfA, hfC⟩)).of_iso
      (nonempty_flatKernel_append_iso w A 0 _ fun m' hm' hA' => ?_)
    obtain rfl := hA'.right_unique hA
    obtain ⟨e⟩ := (nonempty_flatKernel_zigzag w C hm' hfit.2.1
      (by have := hnew.1; omega : j < m')).2
    exact ⟨e.symm⟩
  · obtain ⟨m, hA, hnew⟩ := isPath_append.1 h'
    obtain ⟨hfA, hfit⟩ := (fits_append hA).1 hfit
    simp only [List.cons_append, List.nil_append, FlatWord.IsPath, Fits] at hnew hfit
    have hfC : Fits N m C := by simpa using hfit.2.2
    have hext := isBubbleExtension_flatKernel w C j A 0 (Nat.zero_le N)
      (fun m' hm' => by obtain rfl := hm'.right_unique hA; exact ⟨hfit.2.1, hnew.1⟩) hA
    intro i k
    obtain ⟨hF, hr⟩ := hext.hasDimensions (hV ((fits_append hA).2 ⟨hfA, hfC⟩))
      (fun _ _ hne => shiftCount_eq_zero_of_ne _ hne) i k
    refine ⟨hF, hr.trans ?_⟩
    rw [numCircles_circle A C j h', shiftCount_succ, add_comm]
    simp [Prod.mk_sub_mk]

/-- The flat word of a resolution fits where the diagram does. -/
theorem fits_flatWord : ∀ {ls : List TangleLayer} {u v : List Bool} (σ : ℕ → Bool),
    IsTanglePath u ls v → u.length ≤ N →
      (∀ l ∈ ls, (l.cod Bool.not PEmpty.elim).length ≤ N) →
      Fits N u.length (FlatResolution.flatWord ls σ)
  | [], _, _, _, _, hu, _ => hu
  | l :: ls, _, v, σ, h, hu, hls => by
    obtain ⟨rfl, h⟩ := h
    simp only [FlatResolution.flatWord]
    refine (fits_append (FlatResolution.isPath_pieceSteps l _)).2
      ⟨?_, fits_flatWord σ h (hls l List.mem_cons_self) fun a ha => hls a (List.mem_cons_of_mem _ ha)⟩
    have hcod := hls l List.mem_cons_self
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals
      simp only [FlatResolution.pieceSteps]
      try split_ifs
      all_goals
        simp [Fits, Layer.dom, Layer.cod, Piece.dom, Piece.cod] at hu hcod ⊢
        omega

/-- **The cohomology of a resolution of a diagram counts the choices on its circles**, in blocks
as long as the diagram is wide. -/
theorem finrank_bigradedCohomology_flatKernel_flatWord (D : TangleDiagram [] [])
    (hN : D.width ≤ N) (σ : ℕ → Bool) :
    HasDimensions w (flatKernel w (FlatResolution.flatWord D.1 σ) 0 (Nat.zero_le N))
      (shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) (numCircles (FlatResolution.flatWord D.1 σ))) :=
  finrank_bigradedCohomology_flatKernel w (FlatResolution.isPath_flatWord σ D.2)
    (fits_flatWord σ D.2 (Nat.zero_le N) fun l hl => le_trans (D.length_cod_le_width l hl) hN)

end CautisKamnitzer

end

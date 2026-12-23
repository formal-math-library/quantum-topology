import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Segal

/-!
# The value of a bimodule at the identity of the interval

An object over the interval has cells, which are the two ends of the interval and its identity.  So
a map of bimodules over an inert morphism is coCartesian as soon as its value at the identity of the
interval is, and a map of bimodules over the same object is invertible as soon as this value is.

## Main definitions and results

* `Checks.MoritaMapping.middle`: the identity of the interval.
* `Checks.MoritaMapping.isCoCartesianEdge_proj_of_middle`
* `Checks.MoritaMapping.isInvertibleEdge_of_middle`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat SatakeTheory

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- A cell of the first coordinate, as a morphism that is the identity in the other coordinates. -/
def headCell (a : SimplexCategory) (J : Fin m → SimplexCategory) (i : Fin a.len) :
    DeltaN.of.{u} (Fin.cons ⦋1⦌ J) ⟶ DeltaN.of (Fin.cons a J) :=
  Fin.cons (SimplexCategory.mkOfSucc i) fun k => 𝟙 (J k)

/-- A cell is a cell of the first coordinate with one of the others. -/
def sigmaCell (a : SimplexCategory) (J : Fin m → SimplexCategory) :
    (Σ _ : Fin a.len, DeltaN.Cell (Fin.cons ⦋1⦌ J : Fin (m + 1) → SimplexCategory)) ≃
      DeltaN.Cell (Fin.cons a J : Fin (m + 1) → SimplexCategory) where
  toFun x := Fin.cons x.1 fun k => x.2 k.succ
  invFun c := ⟨c 0, Fin.cons (0 : Fin 1) fun k => c k.succ⟩
  left_inv := by
    rintro ⟨i, c⟩
    refine congrArg (Sigma.mk i) (funext (Fin.cases ?_ fun k => rfl))
    exact Subsingleton.elim (α := Fin 1) _ _
  right_inv c := funext (Fin.cases rfl fun k => rfl)

/-- The fibre over an object is split by the cells of the first coordinate. -/
theorem splitsFibre_headCell (hp : IsDeltaMonoidal (m + 1) p) (a : SimplexCategory)
    (J : Fin m → SimplexCategory) :
    SplitsFibre (O := (DeltaN.{u} (m + 1))ᵒᵖ) p fun i => (headCell.{u} a J i).op :=
  SplitsFibre.of_comp hp.isCoCartesianFibration (fun _ => hp.segal (Fin.cons ⦋1⦌ J))
    (hp.segal (Fin.cons a J)) (sigmaCell a J) (fun _ => Iso.refl _) fun ⟨i, j⟩ => by
      refine Quiver.Hom.unop_inj (funext (Fin.cases ?_ fun k => ?_))
      · have h : SimplexCategory.mkOfSucc (j 0 : Fin 1) = 𝟙 ⦋1⦌ := by
          rw [Subsingleton.elim (α := Fin 1) (j 0) 0]
          ext i
          fin_cases i <;> rfl
        exact ((Category.id_comp _).trans (Category.id_comp _).symm).trans
          (congrArg (· ≫ SimplexCategory.mkOfSucc i) h.symm)
      · exact (Category.id_comp (SimplexCategory.mkOfSucc (j k.succ))).trans
          (Category.comp_id _).symm

/-- The identity of the interval, as an object over it. -/
def middle : interval.{u} _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk (𝟙 _)))

/-- An object of the simplex category with a map to the interval, as an object over it. -/
abbrev overObj {a : SimplexCategory} (f : a ⟶ ⦋1⦌) : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
  Over.mk (Y := DeltaN.of.{u} fun _ : Fin 1 => a) fun _ => f

/-- The star of the cells of an object over the interval. -/
def overStar {a : SimplexCategory} (f : a ⟶ ⦋1⦌) : Star.{u} a.len ⟶ interval.{u} :=
  starOf (O := (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ) (X := op (overObj f))
    (Y := fun i => op (overObj (SimplexCategory.mkOfSucc i ≫ f))) fun i =>
      (Over.homMk (fun _ => SimplexCategory.mkOfSucc i) rfl : overObj _ ⟶ overObj f).op

theorem overStar_overProj {a : SimplexCategory} (f : a ⟶ ⦋1⦌) :
    overStar.{u} f ≫ NDelta.overProj.{u} _ =
      starOf (O := (DeltaN.{u} 1)ᵒᵖ) (X := op (DeltaN.of fun _ => a))
        (Y := fun _ => op (DeltaN.of fun _ => ⦋1⦌)) fun i =>
          Quiver.Hom.op fun _ => SimplexCategory.mkOfSucc i :=
  starOf_comp _ (Over.forget _).op

/-- Marked maps extend stably from the leaves of the star of the cells of an object over the
interval. -/
theorem isStablyExtendable_overStar (hp : IsDeltaMonoidal (m + 1) p) {a : SimplexCategory}
    (f : a ⟶ ⦋1⦌) (t : (NDelta.{u} m) _⦋0⦌) :
    IsStablyExtendable p (Star.points Star.leaf) Set.univ
      (lift (overStar.{u} f) (SSet.const t) ≫ intervalBase.{u} m) := by
  let J : Fin m → SimplexCategory := ((t : ComposableArrows _ 0).obj 0).unop.shape
  let w : Star.{u} a.len ⟶ NDelta.{u} (m + 1) := starOf fun i => (headCell.{u} a J i).op
  have h : IsStablyExtendable p (Star.points Star.leaf) Set.univ w :=
    isStablyExtendable_starOf hp.isCoCartesianFibration (splitsFibre_headCell hp a J)
  have ht : SSet.const (nerveEquiv.symm (op (DeltaN.of.{u} J))) =
      (SSet.const t : Star.{u} a.len ⟶ NDelta.{u} m) :=
    congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have h₁ : w ≫ NDelta.split.{u} m ≫ fst _ _ = overStar.{u} f ≫ NDelta.overProj.{u} _ :=
    (starOf_comp _ (DeltaN.head m).op).trans (overStar_overProj f).symm
  have h₂ : w ≫ NDelta.split.{u} m ≫ snd _ _ = SSet.const t :=
    ((starOf_comp _ (DeltaN.tail m).op).trans (starOf_id _ _)).trans ht
  have H : w = lift (overStar.{u} f) (SSet.const t) ≫ intervalBase.{u} m := by
    rw [← cancel_mono (NDelta.split.{u} m), intervalBase]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) (by simpa using h₂)
  exact H ▸ h

/-- The map from the interval to itself is constant or the identity. -/
theorem hom_interval_cases (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    (∃ v : Fin 2, f = SimplexCategory.const _ _ v) ∨ f = 𝟙 _ := by
  have h : ∀ x y : Fin 2, f.toOrderHom 0 = x → f.toOrderHom 1 = y → x ≤ y := fun x y hx hy =>
    hx ▸ hy ▸ f.toOrderHom.monotone (Fin.zero_le _)
  have key : ∀ g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌, f.toOrderHom 0 = g.toOrderHom 0 →
      f.toOrderHom 1 = g.toOrderHom 1 → f = g := fun g h₀ h₁ => by
    ext i
    fin_cases i
    exacts [congrArg Fin.val h₀, congrArg Fin.val h₁]
  obtain ⟨x, hx⟩ : ∃ x : Fin 2, f.toOrderHom 0 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 2, f.toOrderHom 1 = y := ⟨_, rfl⟩
  have hxy := h x y hx hy
  by_cases h' : x = y
  · exact Or.inl ⟨x, key _ hx (hy.trans h'.symm)⟩
  · have hd : ∀ x y : Fin 2, x ≤ y → x ≠ y → x = 0 ∧ y = 1 := by decide
    obtain ⟨rfl, rfl⟩ := hd x y hxy h'
    exact Or.inr (key _ hx hy)

/-- The values of an edge of bimodules at the ends of the interval. -/
theorem edgeValue_endpoint (e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌) (v : Fin 2)
    (x : (NDelta.{u} 1) _⦋0⦌) : edgeValue e ((NDelta.endpoint.{u} v).app _ x) =
      (![A, B] v).app _ ((inv (NDelta.split.{u} m)).app _
        ((NDelta.{u} 1).σ 0 x, (deltaBimodules.proj p A B).app _ e)) := by
  have h := congrArg (fun φ : NDelta.{u} 1 ⊗ (deltaBimodules p A B : SSet.{u}) ⟶ C =>
    φ.app _ ((NDelta.{u} 1).σ 0 x, e)) (endpoint_family (𝟙 (deltaBimodules p A B : SSet.{u})) v)
  refine ((edgeValue_app (𝟙 _) e _).trans ?_).trans h
  exact congrArg (fun y => (family (𝟙 (deltaBimodules p A B : SSet.{u}))).app _ (y, e))
    (σ_naturality_apply (NDelta.endpoint.{u} v) 0 x).symm

/-- An edge of bimodules over an inert morphism has coCartesian values if its value at the identity
of the interval is coCartesian. -/
theorem isCoCartesianEdge_edgeValue (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌)
    (hi : NDelta.IsInertEdge ((deltaBimodules.proj p A B).app _ e))
    (he : IsCoCartesianEdge p (edgeValue e middle)) (ζ : interval.{u} _⦋0⦌) :
    IsCoCartesianEdge p (edgeValue e ζ) := by
  obtain ⟨a, f, rfl⟩ : ∃ (a : SimplexCategory) (f : a ⟶ ⦋1⦌),
      ζ = nerveEquiv.symm (op (overObj f)) := by
    obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective ζ
    obtain ⟨⟨T⟩, q, hq⟩ := Over.mk_surjective Z.unop
    obtain ⟨a, rfl⟩ : ∃ a, T = fun _ => a :=
      ⟨T 0, funext fun k => congrArg T (Subsingleton.elim k 0)⟩
    refine ⟨a, q 0, congrArg nerveEquiv.symm (congrArg op (hq.symm.trans (congrArg Over.mk ?_)))⟩
    exact funext fun k => by rw [Subsingleton.elim k 0]
  let g : Δ[1] ⟶ (deltaBimodules p A B : SSet.{u}) := SSet.yonedaEquiv.symm e
  let F : Star.{u} a.len ⊗ Δ[1] ⟶ C := overStar f ▷ Δ[1] ≫ family g
  have hg : g.app _ (stdSimplex.objEquiv.symm (𝟙 _)) = e := yonedaEquiv_symm_app_id e
  have hF : ∀ s : (Star.{u} a.len) _⦋0⦌, F.app _ ((Star.{u} a.len).σ 0 s,
      stdSimplex.objEquiv.symm (𝟙 _)) = edgeValue e ((overStar f).app _ s) := fun s => by
    conv_rhs => rw [← hg]
    rw [edgeValue_app]
    exact congrArg (fun y => (family g).app _ (y, stdSimplex.objEquiv.symm (𝟙 _)))
      (σ_naturality_apply (overStar f) 0 s)
  have hc : (overStar f).app _ (Star.centre _) = nerveEquiv.symm (op (overObj f)) :=
    ComposableArrows.ext₀ rfl
  have hl : ∀ i, (overStar f).app _ (Star.leaf i) =
      nerveEquiv.symm (op (overObj (SimplexCategory.mkOfSucc i ≫ f))) := fun i =>
    ComposableArrows.ext₀ rfl
  rw [← hc, ← hF]
  refine LanglandsSpectral.isCoCartesianEdge_centre hp.isCoCartesianFibration
    (overStar f ▷ _ ≫ interval.{u} ◁ (g ≫ deltaBimodules.proj p A B) ≫ intervalBase.{u} m) ?_ F
    (by rw [Category.assoc, family_comp]) (fun i t => ?_) fun i => ?_
  · have h := isStablyExtendable_overStar hp f
      ((g ≫ deltaBimodules.proj p A B).app _ (LanglandsSpectral.lastPoint 1))
    rwa [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, const_comp, Category.id_comp]
  · refine isCoCartesianEdge_family g (e := (overStar f).app _ (Star.rayEdge i).edge) ?_ t
    have h := NDelta.isInertEdge_cellEdge (fun _ : Fin 1 => a) fun _ => i
    refine (congrArg NDelta.IsInertEdge ?_).mpr h
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (overStar_overProj f) _) _).trans ?_
    exact starOf_rayEdge (O := (DeltaN.{u} 1)ᵒᵖ) (X := op (DeltaN.of fun _ => a))
      (Y := fun _ => op (DeltaN.of fun _ => ⦋1⦌)) (fun i => Quiver.Hom.op fun _ =>
        SimplexCategory.mkOfSucc i) i
  · rw [hF, hl]
    obtain ⟨v, hv⟩ | hv := hom_interval_cases (SimplexCategory.mkOfSucc i ≫ f)
    · have hζ : nerveEquiv.symm (op (overObj (SimplexCategory.mkOfSucc i ≫ f))) =
          (NDelta.endpoint.{u} v).app _ (NDelta.pt fun _ => ⦋1⦌) :=
        ComposableArrows.ext₀ (congrArg (fun q => op (overObj q)) hv)
      rw [hζ, edgeValue_endpoint]
      exact isCoCartesianEdge_ends hA hB v (isInertEdge_degenerate _ _) hi
    · rw [hv]
      exact he

/-- An edge of bimodules over an inert morphism is coCartesian if its value at the identity of the
interval is coCartesian. -/
theorem isCoCartesianEdge_proj_of_middle (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌)
    (hi : NDelta.IsInertEdge ((deltaBimodules.proj p A B).app _ e))
    (he : IsCoCartesianEdge p (edgeValue e middle)) :
    IsCoCartesianEdge (deltaBimodules.proj p A B) e :=
  isCoCartesianEdge_proj_of_values hp.isCoCartesianFibration hA.1 hB.1 e
    (isCoCartesianEdge_edgeValue hp hA hB e hi he)

/-- **A map of bimodules is invertible if its value at the identity of the interval is.** -/
theorem isInvertibleEdge_of_middle (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    {e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌} {J : (NDelta.{u} m) _⦋0⦌}
    (h : (deltaBimodules.proj p A B).app _ e = (NDelta.{u} m).σ 0 J)
    (he : C.IsInvertibleEdge (edgeValue e middle)) :
    (deltaBimodules p A B : SSet.{u}).IsInvertibleEdge e := by
  have := hp.isCoCartesianFibration.1
  have := innerFibration_proj (p := p) hA.1 hB.1
  exact (isCoCartesianEdge_proj_of_middle hp hA hB e (h ▸ isInertEdge_degenerate _ _)
    (isCoCartesianEdge_of_isInvertibleEdge hp.isCoCartesianFibration.1 (Edge.mk' _)
      he)).invStruct_of_degenerate h

end Checks.MoritaMapping

end

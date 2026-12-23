/-
Sections with coCartesian values along the tracks of a homotopy, lifted at a horn at the last
vertex.
-/
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CartesianHorn

/-!
# Horns of sections that are coCartesian along tracks

Let `q : V ⟶ N(D)` be a coCartesian fibration, `u : K ⟶ N(D)` and `H` a homotopy from the
identity of `K` that keeps a part `K₀` and ends in it.  Suppose that at each vertex `k` transport along
the track `u (H k)` is, with a further functor `ψ k`, an equivalence to a product.  Then a family
over `K ⊗ Δ[n + 2]`, given over the horn at the last vertex and over `K₀` and coCartesian along
the tracks, extends as soon as its last edge has invertible image under every `ψ k`: such edges
are Cartesian over restriction to `K₀` (Lurie, *Higher algebra*, proof of 4.2.3.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.trackEdge`: the track of a vertex in the base.
* `FieldTheoryResults.DefectTriple.exists_lift_trackHorn`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.LeftModulesCartesian InfinityCat.CartesianLifts
open InfinityCat.coCartesianArrowsOver
open MonoidalClosed

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D : Type u} [Category.{0} D] {V K : SSet.{u}} {q : V ⟶ nerve D} (u : K ⟶ nerve D)
  (H : Δ[1] ⊗ K ⟶ K) (h₀ : endIncl 0 K ≫ H = 𝟙 K)

/-- The track of a vertex under the homotopy, in the base. -/
def trackEdge (k : K _⦋0⦌) : Edge (u.app _ k) ((endIncl 1 K ≫ H ≫ u).app _ k) :=
  Edge.mk (cylinderEdge (H ≫ u) k)
    ((δ_one_cylinderEdge (H ≫ u) k).trans (congrArg (fun f => f.app _ k)
      (show endIncl 0 K ≫ H ≫ u = u by rw [← Category.assoc, h₀, Category.id_comp])))
    (δ_zero_cylinderEdge (H ≫ u) k)

/-- The family of tracks. -/
abbrev tracks : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  curry (H ≫ u)

variable (q) in
/-- The arrows of `V` over the tracks map to the pairs of a track and an object over its end. -/
abbrev toTrackEnds : coCartesianArrowsOver (q ≫ 𝟙 (nerve D)) (tracks u H) ⟶
    endLifts q (𝟙 (nerve D)) (tracks u H) :=
  toEndLifts q (𝟙 (nerve D)) (tracks u H) fun _ _ => isCoCartesianEdge_id _

/-- Maps to the tracks of the identity are determined by the vertices of `K` under them. -/
theorem trackEnds_hom_ext {T : SSet.{u}} {a b : T ⟶ endLifts q (𝟙 (nerve D)) (tracks u H)}
    (h₁ : a ≫ endLifts.proj q (𝟙 (nerve D)) (tracks u H) =
      b ≫ endLifts.proj q (𝟙 (nerve D)) (tracks u H))
    (h₂ : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) : a = b := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) h₂
  · rw [← cancel_mono (coCartesianArrows (𝟙 (nerve D))).ι]
    have e : arrow (𝟙 (nerve D)) (tracks u H) = proj (𝟙 (nerve D)) (tracks u H) ≫ tracks u H := by
      have := arrow_map (p := 𝟙 (nerve D)) (g := tracks u H)
      rwa [(ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id] at this
    simp only [Category.assoc]
    change a ≫ pullback.fst _ _ ≫ arrow _ _ = b ≫ pullback.fst _ _ ≫ arrow _ _
    rw [e, ← Category.assoc (pullback.fst _ _)]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tracks u H) h₁)).trans
      (Category.assoc _ _ _)
  · simp only [Category.assoc]
    exact h₁

/-- The pairs over a vertex are the objects over the end of its track. -/
theorem exists_isIso_trackEndsFibre (k : K _⦋0⦌) :
    ∃ e : (fibre (endLifts.proj q (𝟙 (nerve D)) (tracks u H)) k : SSet.{u}) ⟶
        (fibre q ((endIncl 1 K ≫ H ≫ u).app _ k) : SSet.{u}),
      IsIso e ∧ e ≫ (fibre q _).ι = (fibre _ k).ι ≫ pullback.snd _ _ := by
  let s := (endIncl 1 K ≫ H ≫ u).app _ k
  let pj := endLifts.proj q (𝟙 (nerve D)) (tracks u H)
  have hend : pullback.snd _ _ ≫ q = pj ≫ endIncl 1 K ≫ H ≫ u := by
    rw [← pullback.condition, ← curry_arrowEnd]
    simp only [pj, Category.assoc]
    exact congrArg (pullback.fst _ _ ≫ ·)
      ((congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans finish_comp)
  let e : (fibre pj k : SSet.{u}) ⟶ (fibre q s : SSet.{u}) :=
    Subcomplex.lift ((fibre pj k).ι ≫ pullback.snd _ _) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hend, ← Category.assoc, fibre_ι_comp, const_comp]))
  obtain ⟨σ, hσ, hσa⟩ := exists_lift (p := 𝟙 (nerve D)) (g := tracks u H)
    (SSet.const k : (fibre q s : SSet.{u}) ⟶ K) (uncurry (SSet.const k ≫ tracks u H))
    (Category.comp_id _) fun _ => isCoCartesianEdge_id _
  let z : (fibre q s : SSet.{u}) ⟶ endLifts q (𝟙 (nerve D)) (tracks u H) :=
    pullback.lift σ (fibre q s).ι (by
      refine Eq.trans ?_ (fibre_ι_comp q s).symm
      refine ((congrArg (σ ≫ ·) ((Category.comp_id _).symm.trans finish_comp)).trans ?_)
      rw [reassoc_of% hσ, curry_arrowEnd, const_comp])
  have hz : z ≫ pj = SSet.const k := by
    simp only [z, pj, pullback.lift_fst_assoc]
    exact hσ
  refine ⟨e, ⟨Subcomplex.lift z (range_le_fibre _ _ _ hz), ?_, ?_⟩, Subcomplex.lift_ι _ _⟩
  · rw [← cancel_mono (fibre pj k).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine trackEnds_hom_ext u H ?_ ?_
    · rw [Category.assoc]
      change e ≫ z ≫ pj = (fibre pj k).ι ≫ pj
      rw [hz, comp_const, fibre_ι_comp]
    · rw [Category.assoc, pullback.lift_snd, Subcomplex.lift_ι]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, pullback.lift_snd, Category.id_comp]

/-- An invertible transformation into a fibre of an inner fibration joins naturally equivalent
maps to the fibre. -/
theorem areNaturallyEquivalent_of_transformation_fibre {X Y S : SSet.{u}} {p : Y ⟶ S}
    [InnerFibration p] {s : S _⦋0⦌} {F G : X ⟶ (fibre p s : SSet.{u})} (c : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ c = F ≫ (fibre p s).ι) (h₁ : ι₁ ≫ c = G ≫ (fibre p s).ι)
    (hp : c ≫ p = SSet.const s) (hc : IsInvertibleTransformation c) :
    AreNaturallyEquivalent F G := by
  let c' : X ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) := Subcomplex.lift c (range_le_fibre _ _ _ hp)
  refine ⟨c', ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · have he : (fibre p s).ι.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c')) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι]
    refine isInvertibleEdge_subcomplex p _ _ (s := s)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p s) _)
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c'))).trans (const_app_one s _))
      (fun a ha _ => mem_fibre_of_app_eq _ ha) ?_
    refine isInvertibleEdge_of_edge_eq ?_ (hc k)
    exact he.symm

/-- The starts of the arrows over a vertex. -/
def trackStart (k : K _⦋0⦌) :
    (fibre (toTrackEnds q u H ≫ endLifts.proj q (𝟙 (nerve D)) (tracks u H)) k : SSet.{u}) ⟶
      (fibre q (u.app _ k) : SSet.{u}) :=
  Subcomplex.lift ((fibre _ k).ι ≫ start (q ≫ 𝟙 (nerve D)) (tracks u H))
    (range_le_fibre _ _ _ (by
      have h : start (q ≫ 𝟙 (nerve D)) (tracks u H) ≫ q =
          proj (q ≫ 𝟙 (nerve D)) (tracks u H) ≫ u := by
        refine ((congrArg (_ ≫ ·) (Category.comp_id q)).symm.trans start_comp).trans ?_
        rw [curry_arrowEnd, ← Category.assoc (lift _ _), h₀, Category.id_comp]
      rw [Category.assoc, h, ← toEndLifts_proj q (𝟙 (nerve D)) (tracks u H) fun _ _ => isCoCartesianEdge_id _,
        ← Category.assoc (fibre _ k).ι, fibre_ι_comp, const_comp]))

/-- The starts of the arrows over a vertex form a trivial fibration. -/
theorem isEquivalence_trackStart (hq : IsCoCartesianFibration q) [Quasicategory K] (k : K _⦋0⦌) :
    IsEquivalence (trackStart (q := q) u H h₀ k) := by
  let r := toTrackEnds q u H
  let pj := endLifts.proj q (𝟙 (nerve D)) (tracks u H)
  have hq' : IsCoCartesianFibration (q ≫ 𝟙 (nerve D)) := by rwa [Category.comp_id]
  have hpr : r ≫ pj = proj (q ≫ 𝟙 (nerve D)) (tracks u H) := toEndLifts_proj _ _ _ _
  have : InnerFibration (r ≫ pj) := by
    rw [hpr]
    exact (isCoCartesianFibration_proj hq').1
  have := hq.1
  have : Quasicategory (fibre (r ≫ pj) k : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre q (u.app _ k) : SSet.{u}) := quasicategory_fibre _ _
  refine isEquivalence_of_trivialFibration _ fun m => ⟨fun {f g} sq => ?_⟩
  have hf : f ≫ (fibre (r ≫ pj) k).ι ≫ proj (q ≫ 𝟙 (nerve D)) (tracks u H) =
      ∂Δ[m].ι ≫ SSet.const k := by
    rw [← hpr, fibre_ι_comp, comp_const, comp_const]
  obtain ⟨σ', h₁, h₂, h₃⟩ := exists_extension (g := tracks u H) hq' ∂Δ[m].ι
    (f ≫ (fibre (r ≫ pj) k).ι) (SSet.const k) (g ≫ (fibre q (u.app _ k)).ι)
    ((Category.assoc _ _ _).trans hf)
    (by
      rw [Category.comp_id, Category.assoc, fibre_ι_comp, comp_const, curry_arrowEnd,
        ← Category.assoc (lift _ _), h₀, Category.id_comp, const_comp])
    (by
      rw [← Category.assoc, ← sq.w, trackStart, Category.assoc, Subcomplex.lift_ι, Category.assoc])
  refine ⟨⟨⟨Subcomplex.lift σ' (range_le_fibre _ _ _ (by rw [hpr, h₂])), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (r ≫ pj) k).ι, Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [← cancel_mono (fibre q (u.app _ k)).ι, trackStart, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, h₃]

/-- **The arrows over a track split**: they are the pairs of their end and the second component
of their start, when transport along the track splits the fibre at the start. -/
theorem isEquivalence_lift_trackEnds (hq : IsCoCartesianFibration q) [Quasicategory K]
    (k : K _⦋0⦌)
    {φ : (fibre q (u.app _ k) : SSet.{u}) ⟶ fibre q ((endIncl 1 K ≫ H ≫ u).app _ k)}
    (hφ : IsAssociatedFunctor q (trackEdge u H h₀ k) φ)
    {N : SSet.{u}} {ψ : (fibre q (u.app _ k) : SSet.{u}) ⟶ N}
    (h : IsEquivalence (lift φ ψ)) :
    IsEquivalence (lift (fibreMap (p := toTrackEnds q u H ≫
        endLifts.proj q (𝟙 (nerve D)) (tracks u H))
      (q := endLifts.proj q (𝟙 (nerve D)) (tracks u H)) (toTrackEnds q u H) rfl k)
      (trackStart u H h₀ k ≫ ψ)) := by
  let r := toTrackEnds q u H
  let pj := endLifts.proj q (𝟙 (nerve D)) (tracks u H)
  have := hq.1
  let st := trackStart (q := q) u H h₀ k
  have hst := isEquivalence_trackStart u H h₀ hq k
  obtain ⟨e, he, heι⟩ := exists_isIso_trackEndsFibre (q := q) u H k
  obtain ⟨hN, hP, -⟩ := id h
  obtain ⟨hφh, hφc, hφ₀, hφ₁⟩ := hφ
  let s := (endIncl 1 K ≫ H ≫ u).app _ k
  let Mk : SSet.{u} := fibre (r ≫ pj) k
  have hMk : (fibre (r ≫ pj) k).ι ≫ proj (q ≫ 𝟙 (nerve D)) (tracks u H) = SSet.const k := by
    rw [← toEndLifts_proj q (𝟙 (nerve D)) (tracks u H) fun _ _ => isCoCartesianEdge_id _]
    exact fibre_ι_comp _ _
  let a : Mk ⊗ Δ[1] ⟶ V :=
    (β_ _ _).hom ≫ uncurry ((fibre (r ≫ pj) k).ι ≫ arrow (q ≫ 𝟙 (nerve D)) (tracks u H))
  let b : Mk ⊗ Δ[1] ⟶ V := st ▷ Δ[1] ≫ hφh
  have ha₀ : ι₀ ≫ a = (fibre (r ≫ pj) k).ι ≫ start (q ≫ 𝟙 (nerve D)) (tracks u H) := by
    rw [← Category.assoc, show ι₀ ≫ (β_ Mk Δ[1]).hom = endIncl 0 Mk from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
    exact (lift_const_uncurry _ 0).trans (Category.assoc _ _ _)
  have hab : b ≫ q = a ≫ q := by
    have hb : b ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (cylinderEdge (H ≫ u) k) := by
      rw [Category.assoc, hφc.1, whiskerRight_snd_assoc]
      rfl
    rw [hb, Category.assoc, ← uncurry_natural_right, Category.assoc]
    have e : arrow (q ≫ 𝟙 (nerve D)) (tracks u H) ≫ (ihom (Δ[1] : SSet.{u})).map q =
        proj (q ≫ 𝟙 (nerve D)) (tracks u H) ≫ tracks u H := by
      refine Eq.trans ?_ arrow_map
      rw [Category.comp_id]
    rw [e, ← Category.assoc, hMk, uncurry_natural_left, uncurry_curry, Equiv.symm_apply_apply]
    rw [← Category.assoc (snd _ _)]
    have e' : snd Mk Δ[1] ≫ lift (𝟙 Δ[1]) (SSet.const k) =
        (β_ Mk Δ[1]).hom ≫ (Δ[1] : SSet.{u}) ◁ SSet.const k :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
    exact (congrArg (· ≫ H ≫ u) e').trans (Category.assoc _ _ _)
  have hq' := hq
  obtain ⟨c, -, -, hc₀, hc₁, hcq, hc⟩ := hq'.exists_homotopy_between_ends a b hab
    (by
      rw [ha₀, ι₀_comp_assoc, hφ₀]
      exact Subcomplex.lift_ι _ _)
    (fun x => by
      have h := isCoCartesianEdge_arrow (p := q ≫ 𝟙 (nerve D)) (g := tracks u H)
        ((fibre (r ≫ pj) k).ι.app _ x)
      rw [← NatTrans.comp_app_apply, ihomEdge_app] at h
      refine (congrArg (fun f : V ⟶ nerve D => IsCoCartesianEdge f _) (Category.comp_id q)).mp
        ((congrArg (IsCoCartesianEdge (q ≫ 𝟙 (nerve D))) (congrArg SSet.yonedaEquiv ?_)).mp h)
      exact (congrArg (· ≫ uncurry ((fibre (r ≫ pj) k).ι ≫ arrow _ _))
        (show lift (𝟙 Δ[1]) (SSet.const x) = lift (SSet.const x) (𝟙 Δ[1]) ≫ (β_ Mk Δ[1]).hom from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))).trans (Category.assoc _ _ _))
    (fun x => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hφc.2 _)
  have hends : ι₁ ≫ a = (fibreMap (p := r ≫ pj) (q := pj) r rfl k ≫ e) ≫ (fibre q s).ι := by
    rw [Category.assoc, heι, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc,
      show r ≫ pullback.snd _ _ = finish (q ≫ 𝟙 (nerve D)) (tracks u H) from
        pullback.lift_snd _ _ _, ← Category.assoc ι₁, show ι₁ ≫ (β_ Mk Δ[1]).hom = endIncl 1 Mk from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
    exact (lift_const_uncurry _ 1).trans (Category.assoc _ _ _)
  have hendb : ι₁ ≫ b = (st ≫ φ) ≫ (fibre q s).ι := by
    rw [ι₁_comp_assoc, hφ₁, Category.assoc]
  have hceq : AreNaturallyEquivalent (fibreMap (p := r ≫ pj) (q := pj) r rfl k ≫ e) (st ≫ φ) := by
    refine areNaturallyEquivalent_of_transformation_fibre c (hc₀.trans hends) (hc₁.trans hendb) ?_ hc
    rw [hcq, ← Category.assoc ι₁ a q, hends, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  have heE : IsEquivalence (e ▷ N) := by
    have : Quasicategory ((fibre pj k : SSet.{u}) ⊗ N) :=
      quasicategory_of_iso (asIso (e ▷ N)).symm
    exact isEquivalence_of_isIso _
  have h₂ := (comp_lift st φ ψ) ▸ hst.comp h
  refine heE.of_comp_right ?_
  rw [lift_whiskerRight]
  exact h₂.of_areNaturallyEquivalent (hceq.lift_left (st ≫ ψ)).symm

/-- The homotopy moves the part on which a family is given into itself. -/
theorem range_track_le (K₀ : K.Subcomplex)
    (hK₀ : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ H) ≤ K₀) {T : SSet.{u}}
    (A : T.Subcomplex) :
    Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (K₀.unionProd A).ι ≫
      lift ((Δ[1] : SSet.{u}) ◁ fst K T ≫ H) (snd _ _ ≫ snd _ _)) ≤ K₀.unionProd A := by
  rintro d _ ⟨⟨t, ⟨⟨k, a⟩, hka⟩⟩, rfl⟩
  refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hka with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    exact hK₀ d ⟨(t, ⟨k, h⟩), rfl⟩

/-- **Families coCartesian along the tracks lift at the last horn.**  A family over `K ⊗ Δ[n + 2]`
given over the horn at the last vertex and over the part kept by the homotopy extends when the
last edge has invertible image under the second components at every vertex. -/
theorem exists_lift_trackHorn (hq : IsCoCartesianFibration q) [Quasicategory K]
    (K₀ : K.Subcomplex) (hK₀ : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ H) ≤ K₀)
    (hend : Subcomplex.range (endIncl 1 K ≫ H) ≤ K₀)
    (N : K _⦋0⦌ → SSet.{u}) [∀ k, Quasicategory (N k)]
    (ψ : ∀ k, (fibre q (u.app _ k) : SSet.{u}) ⟶ N k)
    (hψ : ∀ k, ∃ φ, IsAssociatedFunctor q (trackEdge u H h₀ k) φ ∧
      IsEquivalence (lift φ (ψ k)))
    {n : ℕ} (S : (K₀.unionProd Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ V)
    (hS : S ≫ q = (K₀.unionProd Λ[n + 2, Fin.last (n + 2)]).ι ≫ fst _ _ ≫ u)
    (hcoc : ∀ b : (K₀.unionProd Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (cylinderEdge
        (Subcomplex.lift _ (range_track_le H K₀ hK₀ Λ[n + 2, Fin.last (n + 2)]) ≫ S) b))
    (hinv : ∀ (k : K _⦋0⦌) (l : (Δ[n + 2] : SSet.{u}) _⦋1⦌)
      (hl : ∀ j, (Fin.last (n + 1)).castSucc ≤ stdSimplex.asOrderHom l j)
      (h : S.app _ ⟨(K.σ 0 k, l), (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (mem_horn_of_last_le l hl))⟩ ∈ (fibre q (u.app _ k)).obj (op ⦋1⦌)),
      stdSimplex.asOrderHom l 1 = Fin.last (n + 2) →
        (N k).IsInvertibleEdge ((ψ k).app _ ⟨_, h⟩)) :
    ∃ L : K ⊗ Δ[n + 2] ⟶ V,
      (K₀.unionProd Λ[n + 2, Fin.last (n + 2)]).ι ≫ L = S ∧ L ≫ q = fst _ _ ≫ u := by
  let W := nerve D
  let g := tracks u H
  let D' := K₀.unionProd (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  let HD : Δ[1] ⊗ (D' : SSet.{u}) ⟶ (D' : SSet.{u}) :=
    Subcomplex.lift _ (range_track_le H K₀ hK₀ _)
  have hHD : HD ≫ D'.ι = (Δ[1] : SSet.{u}) ◁ D'.ι ≫
      lift ((Δ[1] : SSet.{u}) ◁ fst K _ ≫ H) (snd _ _ ≫ snd _ _) := Subcomplex.lift_ι _ _
  have hq' : IsCoCartesianFibration (q ≫ 𝟙 W) := by rwa [Category.comp_id]
  have hid := isCoCartesianFibration_id W
  have hc : ∀ e : V _⦋1⦌, IsCoCartesianEdge (q ≫ 𝟙 W) e → IsCoCartesianEdge (𝟙 W) (q.app _ e) :=
    fun _ _ => isCoCartesianEdge_id _
  have hiso : InfinityCat.IsIsofibration q := isIsofibration_of_isCoCartesianFibration hq
  have hr : InfinityCat.IsIsofibration (toTrackEnds q u H) :=
    isIsofibration_toEndLifts hiso hid hq' hc
  have hp := isCoCartesianFibration_endLifts (f := g) hiso hid hq' hc
  have hrp : toTrackEnds q u H ≫ endLifts.proj q (𝟙 W) g = proj (q ≫ 𝟙 W) g :=
    toEndLifts_proj _ _ _ _
  have hlim : IsCoCartesianFibration (toTrackEnds q u H ≫ endLifts.proj q (𝟙 W) g) := by
    rw [hrp]; exact isCoCartesianFibration_proj hq'
  -- the arrows along the tracks on the given part
  obtain ⟨f, hfτ, hfa⟩ := exists_lift (p := q ≫ 𝟙 W) (g := g) (D'.ι ≫ fst _ _) (HD ≫ S)
    (by
      rw [Category.comp_id, Category.assoc, hS, reassoc_of% hHD, lift_fst_assoc,
        Category.assoc, uncurry_natural_left, uncurry_curry,
        MonoidalCategory.whiskerLeft_comp_assoc])
    (fun b => by
      rw [Category.comp_id]
      exact hcoc b)
  -- the ends
  let e₁ : K ⊗ Δ[n + 2] ⟶ (D' : SSet.{u}) := Subcomplex.lift ((endIncl 1 K ≫ H) ▷ Δ[n + 2]) (by
    rintro d _ ⟨a, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hend _ ⟨a.1, rfl⟩)))
  have he₁ : e₁ ≫ D'.ι = (endIncl 1 K ≫ H) ▷ Δ[n + 2] := Subcomplex.lift_ι _ _
  obtain ⟨σ, hσ, -⟩ := exists_lift (p := 𝟙 W) (g := g) (fst K Δ[n + 2])
    (uncurry (fst K Δ[n + 2] ≫ g)) (Category.comp_id _) fun _ => isCoCartesianEdge_id _
  let T : K ⊗ Δ[n + 2] ⟶ endLifts q (𝟙 W) g := pullback.lift σ (e₁ ≫ S) (by
    rw [Category.assoc, hS, reassoc_of% he₁, whiskerRight_fst_assoc]
    refine (congrArg (σ ≫ ·) ((Category.comp_id _).symm.trans finish_comp)).trans ?_
    rw [reassoc_of% hσ, curry_arrowEnd]
    exact congrArg (fst K Δ[n + 2] ≫ ·) (Category.assoc _ _ _).symm)
  have hT : T ≫ endLifts.proj q (𝟙 W) g = fst _ _ := by
    simp only [T, pullback.lift_fst_assoc]
    exact hσ
  have hHD₁ : endIncl 1 _ ≫ HD = D'.ι ≫ e₁ := by
    rw [← cancel_mono D'.ι, Category.assoc, hHD, Category.assoc, he₁,
      ← endIncl_naturality_assoc]
    refine congrArg (D'.ι ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerRight_fst, Category.assoc, lift_fst, ← endIncl_naturality_assoc]
    · simp
  have hfr : f ≫ toTrackEnds q u H = D'.ι ≫ T := by
    refine trackEnds_hom_ext u H ?_ ?_
    · rw [Category.assoc, hrp, Category.assoc, hT, hfτ]
    · rw [Category.assoc, show toTrackEnds q u H ≫ pullback.snd _ _ = finish (q ≫ 𝟙 W) g from
        pullback.lift_snd _ _ _, Category.assoc, pullback.lift_snd, ← Category.assoc f, hfa,
        curry_arrowEnd, reassoc_of% hHD₁]
  have hf₀ : f ≫ start (q ≫ 𝟙 W) g = S := by
    rw [← Category.assoc, hfa, curry_arrowEnd, ← Category.assoc, show endIncl 0 _ ≫ HD = 𝟙 _ from ?_,
      Category.id_comp]
    rw [← cancel_mono D'.ι, Category.assoc, hHD, ← endIncl_naturality_assoc, Category.id_comp]
    refine Eq.trans (congrArg (D'.ι ≫ ·) (CartesianMonoidalCategory.hom_ext _ (𝟙 _) ?_ ?_))
      (Category.comp_id _)
    · rw [Category.id_comp, Category.assoc, lift_fst, ← endIncl_naturality_assoc, h₀,
        Category.comp_id]
    · simp
  choose φ hφ hφe using hψ
  obtain ⟨L, hL, hLr⟩ := exists_lift_lastHorn hr hp hlim
    (fun e he => isCoCartesianEdge_toEndLifts hiso hid hq' hc (hrp ▸ he)) N
    (fun k => trackStart u H h₀ k ≫ ψ k)
    (fun k => isEquivalence_lift_trackEnds u H h₀ hq k (hφ k) (hφe k)) D'
    (fun d x hx => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hx))
    (by
      rintro d _ ⟨⟨t, ⟨⟨k, a⟩, hka⟩⟩, rfl⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hka with h | h
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl (range_lastPinch_le _ ⟨(t, ⟨a, h⟩), rfl⟩))
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    f T hfr hT (fun k l hl h hlast => by
      have e : ((trackStart (q := q) u H h₀ k).app _ ⟨_, h⟩).1 = S.app _ ⟨(K.σ 0 k, l),
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (mem_horn_of_last_le l hl))⟩ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ _) _
      have hm := ((trackStart (q := q) u H h₀ k).app _ ⟨_, h⟩).2
      rw [e] at hm
      have := hinv k l hl hm hlast
      rw [show (⟨_, hm⟩ : (fibre q (u.app _ k) : SSet.{u}) _⦋1⦌) =
        (trackStart (q := q) u H h₀ k).app _ ⟨_, h⟩ from Subtype.ext e.symm] at this
      exact this)
  refine ⟨L ≫ start (q ≫ 𝟙 W) g, by rw [reassoc_of% hL, hf₀], ?_⟩
  rw [Category.assoc]
  refine (congrArg (L ≫ ·) ((congrArg (_ ≫ ·) (Category.comp_id q)).symm.trans start_comp)).trans ?_
  rw [curry_arrowEnd, ← Category.assoc (endIncl 0 K), h₀, Category.id_comp, ← hrp,
    Category.assoc, reassoc_of% hLr, ← Category.assoc T, hT]

end FieldTheoryResults.DefectTriple

end

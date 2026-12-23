/-
Split functors of two variables pulled back along maps of their algebra part.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TrackEdgeLift

/-!
# Pulling back along maps of the algebra part

An edge into the algebra part of a functor of two variables on split families lifts to an edge
into it with invertible restriction to the module colour: the source is coCartesian on pairs of
coCartesian edges because the tracks and the projections to the module points detect such edges
(Lurie, *Higher algebra*, 4.2.3.2).

## Main results

* `FieldTheoryResults.DefectTriple.exists_edge_restrictSplitToAlgebra`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat ChainFactorization InfinityCat.LeftModulesCartesian
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- A family of functors with one member set apart is jointly an equivalence when that member and
the product of the others are. -/
theorem isEquivalence_pi_lift_option {A : SSet.{u}} {ι : Type u}
    {Z : Option ι → SSet.{u}} (G : ∀ c, A ⟶ Z c)
    (hG : IsEquivalence (lift (G none) (Pi.lift fun i => G (some i)))) :
    IsEquivalence (Pi.lift G) := by
  have := hG.1
  have := hG.2.1
  let e : (Z none ⊗ ∏ᶜ fun i => Z (some i)) ⟶ ∏ᶜ Z :=
    Pi.lift fun c => match c with
      | none => fst _ _
      | some i => snd _ _ ≫ Pi.π (fun i => Z (some i)) i
  let e' : (∏ᶜ Z) ⟶ Z none ⊗ ∏ᶜ fun i => Z (some i) :=
    lift (Pi.π Z none) (Pi.lift fun i => Pi.π Z (some i))
  have h₁ : e ≫ e' = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp, Pi.lift_π]
    · refine Pi.hom_ext _ _ fun i => ?_
      rw [Category.id_comp, Category.assoc, Category.assoc, lift_snd_assoc, Pi.lift_π, Pi.lift_π]
  have h₂ : e' ≫ e = 𝟙 _ := Pi.hom_ext _ _ fun c => by
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    cases c with
    | none => exact lift_fst _ _
    | some i => rw [lift_snd_assoc, Pi.lift_π]
  have : IsIso e := ⟨e', h₁, h₂⟩
  have : Quasicategory (∏ᶜ Z : SSet.{u}) := quasicategory_of_iso (asIso e)
  have h := hG.comp (isEquivalence_of_isIso (F := e))
  have : lift (G none) (Pi.lift fun i => G (some i)) ≫ e = Pi.lift G :=
    Pi.hom_ext _ _ fun c => by cases c <;> simp [e]
  rwa [this] at h

/-- An edge whose composite with an invertible edge is coCartesian is coCartesian. -/
theorem isCoCartesianEdge_of_comp_invertible [Quasicategory V] (hq : InnerFibration q)
    {a b c : V _⦋0⦌} {e : Edge a b} {r : Edge b c} {k : Edge a c}
    (h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
      HomotopyCategory.homMk k.toTruncated)
    (hr : V.IsInvertibleEdge r.edge) (hk : IsCoCartesianEdge q k.edge) :
    IsCoCartesianEdge q e.edge := by
  have := (isInvertibleEdge_iff_isIso_homMk r).1 hr
  obtain ⟨r', hr'⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk r.toTruncated))
  refine IsCoCartesianEdge.comp_of_homMk_eq hq (f := k) (g := r')
    (by rw [hr', ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]) hk
    (isCoCartesianEdge_of_isInvertibleEdge hq r'
      ((isInvertibleEdge_iff_isIso_homMk r').2 (by rw [hr']; infer_instance)))

/-- The projection of the module colour to its point is the identity. -/
theorem toModule_moduleColour {i : Fin moduleColour.{u}.obj.points.1}
    (hi : i ∈ moduleColour.{u}.obj.points.2) : toModule moduleColour.{u} hi = 𝟙 _ := by
  have h : ∀ j : Fin moduleColour.{u}.obj.points.1, j = i :=
    fun j => Subsingleton.elim (α := Fin 1) j i
  refine ObjectProperty.hom_ext _ (ModuleFamily.hom_ext (funext fun j => ?_) (funext fun t => ?_)
    (funext fun a => ?_))
  · exact (if_pos (h j)).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · exact congrArg (fun x => [x]) (h t).symm
  · exact (if_pos (Subsingleton.elim (α := Fin 1) _ _)).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The edge from the first end to the second. -/
def unitArrow : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

/-- The value of a homotopy at an edge at one of its ends. -/
theorem app_end {K W : SSet.{u}} (L : Δ[1] ⊗ K ⟶ W) (i : Fin 2) (e : K _⦋1⦌) :
    L.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), e) =
      (endIncl i _ ≫ L).app (op ⦋1⦌) e :=
  congrArg (fun a => L.app (op ⦋1⦌) (a, e)) (const_app_one (A := K) _ e).symm

/-- An edge of maps on the pairs, with invertible second components into a split functor of two
variables, is invertible at the module colour. -/
theorem isInvertibleEdge_at_module [IsSymmetricMonoidal q] [Quasicategory E]
    (L : Δ[1] ⊗ (nerve SplitFamily.{u} ⊗ E) ⟶ V) (hLq : L ≫ q = snd _ _ ≫ splitProj p)
    (hinv : ∀ k (h : cylinderEdge L k ∈ (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌)),
      (moduleValues p q k).IsInvertibleEdge ((modulePoints (p := p) q k).app _ ⟨_, h⟩))
    (x : E _⦋0⦌) :
    V.IsInvertibleEdge (cylinderEdge L (nerveEquiv.symm moduleColour, x)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let mv : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌ := (nerveEquiv.symm moduleColour, x)
  let c : ModulePoint mv := ⟨⟨(0 : Fin 1), Set.mem_univ _⟩⟩
  have hpt : (pointEdge mv c).edge = (nerve SplitFamily.{u} ⊗ E).σ 0 mv :=
    Prod.ext ((congrArg ComposableArrows.mk₁ (toModule_moduleColour c.down.2)).trans
      (congrArg Edge.edge (nerve.edgeMk_id (C := SplitFamily.{u}) moduleColour))) rfl
  let l := (pairEdge unitArrow (Edge.id mv)).map L
  have hl : l.edge = cylinderEdge L mv := (cylinderEdge_eq_app L mv).symm
  have hbase : q.app _ l.edge = NFin.{u}.σ 0 ((splitProj p).app _ mv) :=
    (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌) (pairEdge unitArrow (Edge.id mv)).edge)
      hLq).trans (σ_naturality_apply (splitProj p) 0 mv)
  have hm : cylinderEdge L mv ∈ (fibre q ((splitProj p).app _ mv)).obj (op ⦋1⦌) :=
    mem_fibre_of_app_eq (SimplexCategory.σ 0) ((congrArg (q.app _) hl.symm).trans hbase)
  let L' := Edge.mk' (X := (fibre q ((splitProj p).app _ mv) : SSet.{u})) ⟨_, hm⟩
  have := quasicategory_moduleValues (p := p) (q := q) mv
  have hF : (fibre q ((splitProj p).app _ (moduleVertex mv)) : SSet.{u}).IsInvertibleEdge
      (L'.map (modulePoints (p := p) q mv ≫ Pi.π _ c)).edge :=
    InfinityCat.LocalizationExistence.isInvertibleEdge_app (Pi.π (fun _ : ModulePoint mv =>
      (fibre q ((splitProj p).app _ (moduleVertex mv)) : SSet.{u})) c) (hinv mv hm)
  have hc : IsCoCartesianEdge q l.edge := by
    refine (isAssociatedFunctor_modulePoints mv c).isCoCartesianEdge_of_compStruct hq L' hF
      (e := Edge.id _) hl (isCoCartesianEdge_σ hq.1 _) ?_ ⟨Edge.CompStruct.compId l⟩
    rw [Edge.map_edge, hpt, σ_naturality_apply]
    refine (σ_naturality_apply q 0 _).trans (congrArg _ ?_)
    exact congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, mv)) hLq
  obtain ⟨I⟩ := hc.invStruct_of_degenerate hbase
  have h := (isInvertibleEdge_iff_edge _).1 (CoreKan.isInvertibleEdge_of_invStruct I)
  rwa [hl] at h

/-- The projections to the module points of the source are coCartesian. -/
theorem isCoCartesianEdge_source_point [IsSymmetricMonoidal q] [Quasicategory E]
    (hp : InnerFibration p)
    (L : Δ[1] ⊗ (nerve SplitFamily.{u} ⊗ E) ⟶ V) (hLq : L ≫ q = snd _ _ ≫ splitProj p)
    (hinv : ∀ k (h : cylinderEdge L k ∈ (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌)),
      (moduleValues p q k).IsInvertibleEdge ((modulePoints (p := p) q k).app _ ⟨_, h⟩))
    (hy : ∀ w, IsCoCartesianEdge moduleEnvelope ((splitPairs E).app _ w).1 →
      IsCoCartesianEdge p ((splitPairs E).app _ w).2 →
      IsCoCartesianEdge q ((endIncl 1 _ ≫ L).app _ w))
    (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) (c : ModulePoint k) :
    IsCoCartesianEdge q ((endIncl 0 _ ≫ L).app _ (pointEdge k c).edge) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let F₁ := (pairEdge unitArrow (Edge.id k)).map L
  let F₂ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) (pointEdge k c)).map L
  let F₃ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 0)) (pointEdge k c)).map L
  let F₄ := (pairEdge unitArrow (Edge.id (moduleVertex k))).map L
  have hF₁ : F₁.edge = cylinderEdge L k := (cylinderEdge_eq_app L k).symm
  have hbase : q.app _ F₁.edge = NFin.{u}.σ 0 ((splitProj p).app _ k) :=
    (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌) (pairEdge unitArrow (Edge.id k)).edge)
      hLq).trans (σ_naturality_apply (splitProj p) 0 k)
  have hm : cylinderEdge L k ∈ (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌) :=
    mem_fibre_of_app_eq (SimplexCategory.σ 0) ((congrArg (q.app _) hF₁.symm).trans hbase)
  let L' := Edge.mk' (X := (fibre q ((splitProj p).app _ k) : SSet.{u})) ⟨_, hm⟩
  have := quasicategory_moduleValues (p := p) (q := q) k
  have hF : (fibre q ((splitProj p).app _ (moduleVertex k)) : SSet.{u}).IsInvertibleEdge
      (L'.map (modulePoints (p := p) q k ≫ Pi.π _ c)).edge :=
    InfinityCat.LocalizationExistence.isInvertibleEdge_app (Pi.π (fun _ : ModulePoint k =>
      (fibre q ((splitProj p).app _ (moduleVertex k)) : SSet.{u})) c) (hinv k hm)
  have hF₂ : IsCoCartesianEdge q F₂.edge := by
    refine (congrArg (IsCoCartesianEdge q) (app_end L 1 (pointEdge k c).edge)).mpr ?_
    refine hy _ ?_ ?_ <;> rw [splitPairs_pointEdge]
    · exact isCoCartesianEdge_toModule _ _
    · exact isCoCartesianEdge_σ hp _
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk F₁.toTruncated ≫ HomotopyCategory.homMk F₂.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff F₁ F₂ g).2 hg.symm
  have hgc : IsCoCartesianEdge q g.edge :=
    (isAssociatedFunctor_modulePoints k c).isCoCartesianEdge_of_compStruct hq L' hF hF₁ hF₂
      (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app (op ⦋1⦌)
        (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) (pointEdge k c)).edge) hLq) ⟨t⟩
  have hF₄ : V.IsInvertibleEdge F₄.edge :=
    (congrArg V.IsInvertibleEdge (cylinderEdge_eq_app L (moduleVertex k))).mp
      (isInvertibleEdge_at_module L hLq hinv k.2)
  exact (congrArg (IsCoCartesianEdge q) (app_end L 0 (pointEdge k c).edge)).mp
    (isCoCartesianEdge_of_comp_invertible hq.1 (e := F₃) (r := F₄) (k := g)
      ((homMk_square L unitArrow (pointEdge k c)).symm.trans hg.symm) hF₄ hgc)

/-- **The source is coCartesian on pairs of coCartesian edges.** -/
theorem coCartesianPairs_source [IsSymmetricMonoidal q] [Quasicategory E] (hp : InnerFibration p)
    (L A : Δ[1] ⊗ (nerve SplitFamily.{u} ⊗ E) ⟶ V) (hLq : L ≫ q = snd _ _ ≫ splitProj p)
    (hinv : ∀ k (h : cylinderEdge L k ∈ (fibre q ((splitProj p).app _ k)).obj (op ⦋1⦌)),
      (moduleValues p q k).IsInvertibleEdge ((modulePoints (p := p) q k).app _ ⟨_, h⟩))
    (hy : ∀ w, IsCoCartesianEdge moduleEnvelope ((splitPairs E).app _ w).1 →
      IsCoCartesianEdge p ((splitPairs E).app _ w).2 →
      IsCoCartesianEdge q ((endIncl 1 _ ≫ L).app _ w))
    (hAq : A ≫ q = dropTracks E ≫ splitProj p) (hA₀ : endIncl 0 _ ≫ A = endIncl 0 _ ≫ L)
    (hA₁ : ∀ w, IsCoCartesianEdge moduleEnvelope ((splitPairs E).app _ w).1 →
      IsCoCartesianEdge p ((splitPairs E).app _ w).2 →
      IsCoCartesianEdge q ((endIncl 1 _ ≫ A).app _ w))
    (hAc : ∀ k, IsCoCartesianEdge q (cylinderEdge A k)) :
    homVertexEquiv _ V (endIncl 0 _ ≫ L) ∈ coCartesianPairs p q (splitPairs E) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let X₀ := endIncl 0 (nerve SplitFamily.{u} ⊗ E) ≫ L
  let z₀ := (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
  let z₁ := (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)
  rintro ⟨ef, e'⟩ he he'
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective ef
  change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _ (ComposableArrows.mk₁ f))
    at he
  rw [CategoryTheory.nerveMap_app_mk₁] at he
  change IsCoCartesianEdge p e' at he'
  rw [Equiv.symm_apply_apply]
  let ee : Edge (E.δ 1 e') (E.δ 0 e') := Edge.mk' e'
  let fe : Edge (X := nerve SplitFamily.{u} ⊗ E) (nerveEquiv.symm X, E.δ 1 e')
      (nerveEquiv.symm Y, E.δ 0 e') := pairEdge (nerve.edgeMk f) ee
  let k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌ := (nerveEquiv.symm X, E.δ 1 e')
  let k' : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌ := (nerveEquiv.symm Y, E.δ 0 e')
  let l := fe.map X₀
  change IsCoCartesianEdge q l.edge
  -- the two kinds of transports
  obtain ⟨φ, hφ, heq⟩ := exists_isEquivalence_modulePoints (p := p) (q := q) k'
  let t : Option (ModulePoint k') → NFin.{u} _⦋0⦌ := fun c => Option.elim c
    ((endIncl 1 _ ≫ dropTracks E ≫ splitProj p).app _ k')
    fun _ => (splitProj p).app _ (moduleVertex k')
  have hbase : q.app _ (X₀.app _ k') = (splitProj p).app _ k' :=
    congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋0⦌) k')
      (show X₀ ≫ q = splitProj p by
        rw [Category.assoc, hLq, lift_snd_assoc, Category.id_comp])
  have key : ∀ (s : NFin.{u} _⦋0⦌) (_ : s = (splitProj p).app _ k'),
      ∃ (φs : ∀ c, Edge s (t c)) (F : ∀ c, (fibre q s : SSet.{u}) ⟶ fibre q (t c)),
        (∀ c, IsAssociatedFunctor q (φs c) (F c)) ∧ IsEquivalence (Pi.lift F) ∧
        (φs none).edge = cylinderEdge (dropTracks E ≫ splitProj p) k' ∧
        ∀ c, (φs (some c)).edge = (splitProj p).app _ (pointEdge k' c).edge := by
    rintro _ rfl
    refine ⟨fun c => match c with
      | none => trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E) k'
      | some c => (pointEdge k' c).map (splitProj p), fun c => match c with
      | none => φ
      | some c => modulePoints (p := p) q k' ≫ Pi.π _ c, ?_, ?_, rfl, fun _ => rfl⟩
    · rintro (_ | c)
      exacts [hφ, isAssociatedFunctor_modulePoints k' c]
    · refine isEquivalence_pi_lift_option _ ?_
      have : (Pi.lift fun c : ModulePoint k' => modulePoints (p := p) q k' ≫ Pi.π _ c) =
          modulePoints (p := p) q k' := Pi.hom_ext _ _ fun c => Pi.lift_π _ _
      exact (congrArg (fun ψ => IsEquivalence (lift φ ψ)) this).mpr heq
  obtain ⟨φs, F, hF, hFe, hnone, hsome⟩ := key _ hbase
  refine isCoCartesianEdge_of_transports hq l φs F hF hFe fun c => ?_
  rcases c with _ | c
  · -- along the track
    let A₁ := (pairEdge unitArrow (Edge.id k')).map A
    let A₂ := (pairEdge (Edge.id z₁) fe).map A
    let A₃ := (pairEdge (Edge.id z₀) fe).map A
    let A₀ := (pairEdge unitArrow (Edge.id k)).map A
    have hc : ∀ v, IsCoCartesianEdge q ((pairEdge unitArrow (Edge.id v)).map A).edge := fun v =>
      (congrArg (IsCoCartesianEdge q) (cylinderEdge_eq_app A v)).mp (hAc v)
    have hA₂ : IsCoCartesianEdge q A₂.edge :=
      (congrArg (IsCoCartesianEdge q) (app_end A 1 fe.edge)).mpr (hA₁ _
        ((congrArg (IsCoCartesianEdge moduleEnvelope)
          (CategoryTheory.nerveMap_app_mk₁ splitInclusion f)).mpr he) he')
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk A₀.toTruncated ≫ HomotopyCategory.homMk A₂.toTruncated)
    have hsq : HomotopyCategory.homMk A₃.toTruncated ≫ HomotopyCategory.homMk A₁.toTruncated =
        HomotopyCategory.homMk g.toTruncated := (homMk_square A unitArrow fe).symm.trans hg.symm
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff A₃ A₁ g).2 hsq
    have h₀ : A₃.edge = l.edge :=
      (app_end A 0 fe.edge).trans
        (congrArg (fun ψ : _ ⟶ V => ψ.app (op ⦋1⦌) fe.edge) hA₀)
    have hv : ∀ v, A.app _ (z₀, v) = X₀.app _ v := fun v =>
      (congrArg (fun a => A.app (op ⦋0⦌) (a, v)) (InfinityCat.const_app_vertex z₀ v).symm).trans
        (congrArg (fun ψ : _ ⟶ V => ψ.app (op ⦋0⦌) v) hA₀)
    let e₁ : Edge (X₀.app _ k') (A.app _ (z₁, k')) :=
      Edge.mk A₁.edge (A₁.src_eq.trans (hv k')) A₁.tgt_eq
    let g₁ : Edge (X₀.app _ k) (A.app _ (z₁, k')) :=
      Edge.mk g.edge (g.src_eq.trans (hv k)) g.tgt_eq
    refine ⟨_, e₁, g₁, hc k', ?_,
      (IsCoCartesianEdge.comp_of_homMk_eq hq.1 (f := A₀) (g := A₂) (k := g) hg.symm (hc k) hA₂ :),
      ?_⟩
    · refine Eq.trans ?_ (hnone.trans (cylinderEdge_eq_app (dropTracks E ≫ splitProj p) k')).symm
      exact congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋1⦌)
        (pairEdge unitArrow (Edge.id k')).edge) hAq
    · exact HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (e₀₁ := l) (e₁₂ := e₁) (e₀₂ := g₁) s.simplex (s.d₂.trans h₀) s.d₀
          s.d₁).toTruncated
  · -- along a projection to a module point
    obtain ⟨i, hi, hfi⟩ := exists_comp_toModule f he c.down.2
    let ci : ModulePoint k := ⟨⟨i, hi⟩⟩
    let d : Edge (X := nerve SplitFamily.{u} ⊗ E) k (moduleVertex k') :=
      pairEdge (nerve.edgeMk (toModule X hi)) ee
    obtain ⟨t₁⟩ := (nerve.nonempty_compStruct_iff f (toModule Y c.down.2) (toModule X hi)).2 hfi
    have hpc := (pairCompStruct t₁ (Edge.CompStruct.compId ee)).map X₀
    obtain ⟨t₂⟩ := (nerve.nonempty_compStruct_iff (toModule X hi) (𝟙 moduleColour)
      (toModule X hi)).2 (Category.comp_id _)
    have hpc₂ := (pairCompStruct t₂ (Edge.CompStruct.idComp ee)).map X₀
    have hpoint := isCoCartesianEdge_source_point hp L hLq hinv hy
    have hmod : IsCoCartesianEdge q
        ((pairEdge (nerve.edgeMk (𝟙 moduleColour.{u})) ee).map X₀).edge := by
      let m : Edge (X := nerve SplitFamily.{u} ⊗ E) (nerveEquiv.symm moduleColour, E.δ 1 e')
          (nerveEquiv.symm moduleColour, E.δ 0 e') := pairEdge (nerve.edgeMk (𝟙 moduleColour)) ee
      let M₀ := (pairEdge unitArrow (Edge.id (X := nerve SplitFamily.{u} ⊗ E)
        (nerveEquiv.symm moduleColour, E.δ 1 e'))).map L
      let M₁ := (pairEdge unitArrow (Edge.id (X := nerve SplitFamily.{u} ⊗ E)
        (nerveEquiv.symm moduleColour, E.δ 0 e'))).map L
      let M₂ := (pairEdge (Edge.id z₁) m).map L
      have hi : ∀ v, V.IsInvertibleEdge ((pairEdge unitArrow
          (Edge.id (X := nerve SplitFamily.{u} ⊗ E) (nerveEquiv.symm moduleColour, v))).map L).edge :=
        fun v => (congrArg V.IsInvertibleEdge (cylinderEdge_eq_app L _)).mp
          (isInvertibleEdge_at_module L hLq hinv v)
      have hM₂ : IsCoCartesianEdge q M₂.edge :=
        (congrArg (IsCoCartesianEdge q) (app_end L 1 m.edge)).mpr (hy _
          ((congrArg (IsCoCartesianEdge moduleEnvelope)
            (CategoryTheory.nerveMap_app_mk₁ splitInclusion (𝟙 moduleColour))).mpr
              (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun i => i) fun _ => rfl)) he')
      obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
        (HomotopyCategory.homMk M₀.toTruncated ≫ HomotopyCategory.homMk M₂.toTruncated)
      exact (congrArg (IsCoCartesianEdge q) (app_end L 0 m.edge)).mp
        (isCoCartesianEdge_of_comp_invertible hq.1 (e := (pairEdge (Edge.id z₀) m).map L)
          (r := M₁) (k := g) ((homMk_square L unitArrow m).symm.trans hg.symm) (hi _)
          (IsCoCartesianEdge.comp_of_homMk_eq hq.1 hg.symm
            (isCoCartesianEdge_of_isInvertibleEdge hq.1 M₀ (hi _)) hM₂))
    refine ⟨_, (pointEdge k' c).map X₀, d.map X₀, hpoint k' c, ?_,
      IsCoCartesianEdge.comp_of_homMk_eq hq.1
        (HomotopyCategory.homMk_comp_homMk hpc₂.toTruncated) (hpoint k ci) hmod,
      HomotopyCategory.homMk_comp_homMk hpc.toTruncated⟩
    refine Eq.trans ?_ (hsome c).symm
    exact congrArg (fun ψ : _ ⟶ NFin.{u} => ψ.app (op ⦋1⦌) (pointEdge k' c).edge)
      (show X₀ ≫ q = splitProj p by rw [Category.assoc, hLq, lift_snd_assoc, Category.id_comp])

/-- An edge of maps as a homotopy, at its ends. -/
theorem endIncl_braiding_uncurry {A W : SSet.{u}} (g : Δ[1] ⟶ (ihom A).obj W) (i : Fin 2) :
    endIncl i A ≫ (β_ (Δ[1] : SSet.{u}) A).hom ≫ uncurry g =
      (homVertexEquiv A W).symm (g.app _ (stdSimplex.obj₀Equiv.symm i)) := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← Category.assoc]
  exact congrArg (· ≫ uncurry g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

variable (p q) in
/-- **Maps of the algebra part lift from their ends**, with invertible restriction to the module
colour. -/
theorem exists_edge_restrictSplitToAlgebra [IsSymmetricMonoidal q] [Quasicategory E]
    (hp : InnerFibration p) (y : (splitSections p q : SSet.{u}) _⦋0⦌)
    {z : (algebraSections p q : SSet.{u}) _⦋0⦌}
    (f : Edge z ((restrictSplitToAlgebra p q).app _ y)) :
    ∃ (x : (splitSections p q : SSet.{u}) _⦋0⦌) (e : Edge x y),
      (restrictSplitToAlgebra p q).app _ e.edge = f.edge ∧
        (FunTensor p q : SSet.{u}).IsInvertibleEdge
          ((restrictSplitToModule p q).app _ e.edge) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let K : SSet.{u} := nerve SplitFamily.{u} ⊗ E
  have : Quasicategory K := quasicategory_tensorObj _ E
  have := fun k => quasicategory_moduleValues (p := p) (q := q) k
  let K₀ : K.Subcomplex := algebraPart E
  let Y : K ⟶ V := (homVertexEquiv K V).symm y.1
  have hY : Y ≫ q = splitProj p := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 y.2.1,
      Equiv.symm_apply_apply]
  have hyC := (vertex_mem_fullSubcomplex_iff _).1 y.2.2
  let g : Δ[1] ⟶ (ihom (K₀ : SSet.{u})).obj V :=
    SSet.yonedaEquiv.symm f.edge ≫ (algebraSections p q).ι
  let S₀ : Δ[1] ⊗ (K₀ : SSet.{u}) ⟶ V := (β_ _ _).hom ≫ uncurry g
  have hsec : uncurry g ≫ q = fst _ _ ≫ K₀.ι ≫ splitProj p := by
    have h := uncurry_sections_comp (SSet.yonedaEquiv.symm f.edge ≫ Subcomplex.homOfLE
      (inf_le_left : algebraSections p q ≤ sections q (K₀.ι ≫ splitProj p)))
    rw [Category.assoc, Subcomplex.homOfLE_ι] at h
    exact h
  have hS₀ : S₀ ≫ q = snd _ _ ≫ K₀.ι ≫ splitProj p := by
    rw [Category.assoc, hsec, braiding_hom_fst_assoc]
  have hend : ∀ i : Fin 2, (homVertexEquiv (K₀ : SSet.{u}) V).symm
      (g.app _ (stdSimplex.obj₀Equiv.symm i)) = endIncl i _ ≫ S₀ :=
    fun i => (endIncl_braiding_uncurry g i).symm
  have hg₁ : g.app _ (stdSimplex.obj₀Equiv.symm 1) =
      ((restrictSplitToAlgebra p q).app _ y).1 :=
    congrArg Subtype.val ((yonedaEquiv_symm_app_one f.edge).trans f.tgt_eq)
  have hS₁ : endIncl 1 _ ≫ S₀ = K₀.ι ≫ Y := by
    rw [← hend, hg₁]
    exact homVertexEquiv_symm_pre_app K₀.ι y.1
  have hcoc : ∀ i : Fin 2, ∀ w : (K₀ : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge moduleEnvelope ((splitPairs E).app _ w.1).1 →
      IsCoCartesianEdge p ((splitPairs E).app _ w.1).2 →
      IsCoCartesianEdge q ((endIncl i _ ≫ S₀).app _ w) := fun i w h₁ h₂ => by
    rw [← hend]
    exact (vertex_mem_fullSubcomplex_iff _).1 ((SSet.yonedaEquiv.symm f.edge).app _
      (stdSimplex.obj₀Equiv.symm i)).2.2 w h₁ h₂
  obtain ⟨L, A, hLq, hL₀, hL₁, hinv, hAq, hA₀, hA₁, hAc⟩ := exists_lift_trackEdge (splitProj p)
    (dropTracks E) (endIncl_zero_dropTracks E) hq K₀ (range_dropTracks_le E)
    (range_endIncl_one_dropTracks_le E) (fun k => moduleValues p q k)
    (fun k => modulePoints (p := p) q k) (fun k => exists_isEquivalence_modulePoints k) Y hY
    (fun k => by
      rw [cylinderEdge_comp]
      exact isCoCartesianEdge_track hp hyC k)
    S₀ hS₀ hS₁
    (fun b => by
      obtain ⟨t, k⟩ := b
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      let T := trackCylinder (dropTracks E) K₀ (range_dropTracks_le E)
      let d : (K₀ : SSet.{u}) _⦋1⦌ := (T.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
        (Δ[1] ⊗ (K₀ : SSet.{u})).σ 0 (stdSimplex.obj₀Equiv.symm i, k))).2
      have hd : d.1 = cylinderEdge (dropTracks E) k.1 :=
        (cylinderEdge_eq_app (dropTracks E) k.1).symm
      refine (congrArg (IsCoCartesianEdge q) ((cylinderEdge_eq_app (T ≫ S₀) _).trans
        (app_end S₀ i d))).mpr (hcoc i d ?_ ?_) <;>
        rw [hd, splitPairs_cylinderEdge_dropTracks]
      · exact isCoCartesianEdge_toDropModules _
      · have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
        exact isCoCartesianEdge_σ hp _)
    (fun k h => by
      have hk : IsAlgebraFamily (familyAt k.1) := k.2 (𝟙 _)
      exact (isInvertibleEdge_iff_edge (Edge.mk' _)).1
        (isInvertibleEdge_pi _ fun c => absurd c.down.2 (hk _)))
  have hy' : ∀ w : K _⦋1⦌, IsCoCartesianEdge moduleEnvelope ((splitPairs E).app _ w).1 →
      IsCoCartesianEdge p ((splitPairs E).app _ w).2 →
      IsCoCartesianEdge q ((endIncl 1 _ ≫ L).app _ w) := fun w h₁ h₂ => by
    rw [hL₁]
    exact hyC w h₁ h₂
  have hA₁' : ∀ w : K _⦋1⦌, IsCoCartesianEdge moduleEnvelope ((splitPairs E).app _ w).1 →
      IsCoCartesianEdge p ((splitPairs E).app _ w).2 →
      IsCoCartesianEdge q ((endIncl 1 _ ≫ A).app _ w) := fun w h₁ h₂ => by
    obtain ⟨ef, e'⟩ := w
    obtain ⟨X, X', φ, rfl⟩ := ComposableArrows.mk₁_surjective ef
    rw [hA₁]
    let d : K ⟶ (K₀ : SSet.{u}) :=
      Subcomplex.lift (endIncl 1 K ≫ dropTracks E) (range_endIncl_one_dropTracks_le E)
    have hd : (d.app (op ⦋1⦌) (ComposableArrows.mk₁ φ, e')).1 =
        (ComposableArrows.mk₁ (dropModules.map φ), e') :=
      (congrArg (fun ψ : K ⟶ K => ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ, e'))
        (endIncl_one_dropTracks E)).trans
          (Prod.ext (CategoryTheory.nerveMap_app_mk₁ dropModules φ) rfl :
            (nerveMap dropModules ▷ E).app (op ⦋1⦌) (ComposableArrows.mk₁ φ, e') =
              (ComposableArrows.mk₁ (dropModules.map φ), e'))
    refine hcoc 0 (d.app _ (ComposableArrows.mk₁ φ, e')) ?_ ?_
    · rw [hd]
      change IsCoCartesianEdge moduleEnvelope
        ((nerveMap splitInclusion).app _ (ComposableArrows.mk₁ (dropModules.map φ)))
      rw [CategoryTheory.nerveMap_app_mk₁]
      refine isCoCartesianEdge_dropModules_map φ ?_
      change IsCoCartesianEdge moduleEnvelope
        ((nerveMap splitInclusion).app _ (ComposableArrows.mk₁ φ)) at h₁
      rwa [CategoryTheory.nerveMap_app_mk₁] at h₁
    · rw [hd]
      exact h₂
  have hx := coCartesianPairs_source hp L A hLq hinv hy' hAq hA₀ hA₁' hAc
  obtain ⟨G, hG⟩ := exists_hom_sections (π := q) (u := splitProj p) ((β_ K Δ[1]).hom ≫ L)
    ((Category.assoc _ _ _).trans ((congrArg ((β_ K Δ[1]).hom ≫ ·) hLq).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ splitProj p)
        (braiding_hom_snd (X := K) (Y := (Δ[1] : SSet.{u})))))))
  let G₀ := G ≫ (sections q (splitProj p)).ι
  have hGv : ∀ i : Fin 2, G₀.app _ (stdSimplex.obj₀Equiv.symm i) =
      homVertexEquiv K V (endIncl i K ≫ L) := fun i => by
    refine (homVertexEquiv K V).symm.injective ?_
    rw [Equiv.symm_apply_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry, hG, ← Category.assoc]
    exact congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hG₁ : G₀.app _ (stdSimplex.obj₀Equiv.symm 1) = y.1 := by
    rw [hGv, hL₁, Equiv.apply_symm_apply]
  have hr : Subcomplex.range G₀ ≤ splitSections p q := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun t => ?_)
    · rintro d _ ⟨t, rfl⟩
      exact (G.app d t).2
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · exact (hGv 0).symm ▸ hx
      · exact hG₁.symm ▸ hyC
  let W : Δ[1] ⟶ (splitSections p q : SSet.{u}) := Subcomplex.lift G₀ hr
  let e : Edge (W.app _ (stdSimplex.obj₀Equiv.symm 0)) y :=
    Edge.mk (SSet.yonedaEquiv W) (δ_one_yonedaEquiv W)
      ((δ_zero_yonedaEquiv W).trans (Subtype.ext hG₁))
  refine ⟨_, e, ?_, ?_⟩
  · change (restrictSplitToAlgebra p q).app _ (SSet.yonedaEquiv W) = _
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv.apply_symm_apply f.edge]
    refine congrArg SSet.yonedaEquiv ?_
    refine (cancel_mono (algebraSections p q).ι).1 ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (W ≫ ·) (SectionKan.restrict_ι (q := q)
      (P := coCartesianPairs p q (splitPairs E))
      (Q := coCartesianPairs p q ((algebraPart E).ι ≫ splitPairs E))
      (algebraPart E).ι rfl fun _ hs _ e => hs e.1)).trans (uncurry_injective ?_)
    rw [Subcomplex.lift_ι_assoc, SectionKan.uncurry_pre, hG,
      BraidedCategory.braiding_naturality_left_assoc, hL₀, SymmetricCategory.symmetry_assoc]
  · have := SectionKan.quasicategory_fullSections q p
      {s | IsSymMonFunctor p q ((homVertexEquiv E V).symm s)}
    refine (isInvertibleEdge_iff_edge (e.map (restrictSplitToModule p q))).1
      (isInvertibleEdge_fullSections (q := q) (u := p) _ fun x => ?_)
    let B₀ : Set (((ihom E).obj V) _⦋0⦌) :=
      {s | IsSymMonFunctor p q ((homVertexEquiv E V).symm s)}
    let e₁ := (e.map (restrictSplitToModule p q)).map (fullSectionsValue q p B₀ x)
    have hx : (moduleSplitInclusion E).app _ x = (nerveEquiv.symm moduleColour, x) :=
      Prod.ext (InfinityCat.const_app_vertex (K := nerve SplitFamily.{u})
        (nerveEquiv.symm moduleColour) x) rfl
    have he₁ : e₁.edge.1 = cylinderEdge L (nerveEquiv.symm moduleColour, x) := by
      have h₁ : W ≫ restrictSplitToModule p q ≫ fullSectionsValue q p B₀ x ≫ (fibre q _).ι =
          lift (SSet.const ((moduleSplitInclusion E).app _ x)) (𝟙 _) ≫ uncurry G₀ := by
        have hv : fullSectionsValue q p B₀ x ≫ (fibre q (p.app _ x)).ι =
            (fullSections q p B₀).ι ≫ SSet.evalAt V x := by ext d a; rfl
        refine (congrArg (fun φ => W ≫ restrictSplitToModule p q ≫ φ) hv).trans ?_
        refine (congrArg (W ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ SSet.evalAt V x) (SectionKan.restrict_ι (q := q) (P :=
            coCartesianPairs p q (splitPairs E)) (Q := B₀) (moduleSplitInclusion E) _ _)))).trans ?_
        rw [Category.assoc, Subcomplex.lift_ι_assoc]
        have h : lift (SSet.const x) (𝟙 _) ≫ uncurry (G₀ ≫ (pre (moduleSplitInclusion E)).app V) =
            lift (SSet.const ((moduleSplitInclusion E).app _ x)) (𝟙 _) ≫ uncurry G₀ := by
          rw [SectionKan.uncurry_pre, lift_whiskerRight_assoc, const_comp]
        refine Eq.trans ?_ h
        rw [uncurry_eq, SSet.evalAt, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
          ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      change ((restrictSplitToModule p q ≫ fullSectionsValue q p B₀ x ≫ (fibre q _).ι).app _
        (SSet.yonedaEquiv W)) = _
      rw [← SSet.yonedaEquiv_comp, h₁, hx, hG]
      refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ L).symm).trans ?_
      refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ L))
        (CartesianMonoidalCategory.hom_ext _ _
          ((Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·)
            (braiding_hom_fst (X := K) (Y := (Δ[1] : SSet.{u})))).trans
              ((lift_snd _ _).trans (lift_fst _ _).symm)))
          ((Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·)
            (braiding_hom_snd (X := K) (Y := (Δ[1] : SSet.{u})))).trans
              ((lift_fst _ _).trans (lift_snd _ _).symm))))
    have hVi : V.IsInvertibleEdge e₁.edge.1 :=
      (congrArg V.IsInvertibleEdge he₁).mpr (isInvertibleEdge_at_module L hLq hinv x)
    have hbase : q.app _ e₁.edge.1 = NFin.{u}.σ 0 (p.app _ x) :=
      (congrArg (fun φ : (fibre q (p.app _ x) : SSet.{u}) ⟶ NFin.{u} => φ.app (op ⦋1⦌) e₁.edge)
        (fibre_ι_comp q _)).trans (const_app_one _ _)
    obtain ⟨e₂, he₂, hi⟩ := exists_invertible_fibre_edge (q := q) (s := p.app _ x)
      (f := e₁.map (fibre q (p.app _ x)).ι) ((isInvertibleEdge_iff_edge _).2 hVi) hbase
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e₂) (Subtype.ext he₂) hi

end FieldTheoryResults.DefectTriple

end

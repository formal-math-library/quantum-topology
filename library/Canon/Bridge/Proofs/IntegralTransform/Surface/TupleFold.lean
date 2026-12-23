import Canon.Bridge.Proofs.IntegralTransform.Surface.TupleEntries
import Canon.Lemmas.InfinityCat.Operators.TensorTripleUniversal

/-!
# The projection formula for a functor of tuples that computes sheaves

Let `F` compute sheaves and `p` be a map of perfect stacks.  An arrow of pairs over pullback
along `p` that is universal in one entry and invertible in the other has universal image under
the fold: the projection and tensor edges turn it into a map of tensor triples, to which the
projection formula applies (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.TupleComparison.isHomUniversal_fold`
* `DerivedGeometry.Prestack.TupleComparison.keepsFoldLeft`,
  `DerivedGeometry.Prestack.TupleComparison.keepsFoldRight`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.PointedTuple InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open CartesianMonoidalCategory (lift snd lift_snd_assoc)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- The edges of a homotopy commute with the images of an edge, for any edges with these
simplices. -/
theorem homMk_square_of_homotopyTrace {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (H : X ⊗ Δ[1] ⟶ Y) {a a' : X _⦋0⦌} (e : Edge a a') {x y w z : Y _⦋0⦌} (v : Edge x y)
    (s : Edge y z) (r : Edge x w) (b : Edge w z) (hv : v.edge = (ι₀ ≫ H).app _ e.edge)
    (hs : s.edge = homotopyTrace H a') (hr : r.edge = homotopyTrace H a)
    (hb : b.edge = (ι₁ ≫ H).app _ e.edge) :
    HomotopyCategory.homMk v.toTruncated ≫ HomotopyCategory.homMk s.toTruncated =
      HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk b.toTruncated :=
  HoCat.square_congr (HoCat.component_natural (C := (⟨X, inferInstance⟩ : SSet.QCat.{u}))
    (D := ⟨Y, inferInstance⟩) (f := ObjectProperty.homMk (ι₀ ≫ H))
    (g := ObjectProperty.homMk (ι₁ ≫ H)) H rfl rfl e) hv.symm hs.symm hr.symm hb.symm

end InfinityCat

namespace DerivedGeometry.Prestack.TupleComparison

variable {k : Type u} [CommRing k] {F : PointedTuple (Prestack k) ⥤ SSet.{u + 1}}
  (T : TupleComparison F)

include T

/-- **The fold keeps arrows that are universal in one entry and invertible in the other.** -/
theorem isHomUniversal_fold {W' W : Prestack k} (p : W' ⟶ W) (hW' : IsPerfectQC W')
    (hW : IsPerfectQC W) {c : (F.obj ((constant 2).obj (op W))) _⦋0⦌}
    {d : (F.obj ((constant 2).obj (op W'))) _⦋0⦌}
    (α : Edge ((F.map ((constant 2).map p.op)).app _ c) d)
    (δ : ∀ i : Fin 2, Edge
      ((entryMap F p).app _ ((F.map (((constant 2).obj (op W)).inert i)).app _ c))
      ((F.map (((constant 2).obj (op W')).inert i)).app _ d))
    (hδ : ∀ i : Fin 2, (δ i).edge = (F.map (((constant 2).obj (op W')).inert i)).app _ α.edge)
    (h : (IsHomUniversal (entryMap F p) (δ 0) ∧ IsInvertibleEdge (δ 1)) ∨
      (IsInvertibleEdge (δ 0) ∧ IsHomUniversal (entryMap F p) (δ 1)))
    (γ : Edge ((entryMap F p).app _ ((F.map (fold 2 W)).app _ c))
      ((F.map (fold 2 W')).app _ d))
    (hγ : γ.edge = (F.map (fold 2 W')).app _ α.edge) : IsHomUniversal (entryMap F p) γ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have := T.quasicategory
  obtain ⟨G, adj, -, hpf⟩ := exists_qcPushforward hq hmod p hW' hW
  let f := isSymmetricMonoidalFunctor_qcPullback hq p
  have hpair : F.map ((constant 2).map p.op) ≫ T.evalPair W' = T.evalPair W ≫ qcPullback p := by
    rw [← T.projection_start W' 0, ← T.projection_start W 0, ← Category.assoc, ← ι₀_comp,
      Category.assoc, T.projection_natural, Category.assoc]
  have hev : ∀ z, (T.eval W').app (op ⦋0⦌) ((entryMap F p).app _ z) =
      (InfinityCat.underlyingMap (qcPullback p) (qcPullback_proj p)).app _ ((T.eval W).app _ z) :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (T.eval_natural p) (op ⦋0⦌)) z
  have : Quasicategory (QCTensor W' : SSet.{u + 1}) := quasicategory_total (qcMonoidal hq W')
  -- the edges of the two tensor triples
  let r : ∀ (V : Prestack k) (i : Fin 2) (z : (F.obj ((constant 2).obj (op V))) _⦋0⦌),
      Edge ((T.evalPair V).app _ z)
        ((T.eval V).app _ ((F.map (((constant 2).obj (op V)).inert i)).app _ z)).1 :=
    fun V i z => TwoCells.componentEdge (C := ⟨F.obj _, T.quasicategory _⟩)
      (D := ⟨(qcMonoidal hq V).total, quasicategory_total _⟩)
      (f := ObjectProperty.homMk (T.evalPair V)) (g := ObjectProperty.homMk
        (F.map (((constant 2).obj (op V)).inert i) ≫ T.eval V ≫ (QC V).ι))
      (T.projection V i) (T.projection_start V i) (T.projection_end V i) z
  let t : ∀ (V : Prestack k) (z : (F.obj ((constant 2).obj (op V))) _⦋0⦌),
      Edge ((T.evalPair V).app _ z) ((T.eval V).app _ ((F.map (fold 2 V)).app _ z)).1 :=
    fun V z => TwoCells.componentEdge (C := ⟨F.obj _, T.quasicategory _⟩)
      (D := ⟨(qcMonoidal hq V).total, quasicategory_total _⟩)
      (f := ObjectProperty.homMk (T.evalPair V)) (g := ObjectProperty.homMk
        (F.map (fold 2 V) ≫ T.eval V ≫ (QC V).ι))
      (T.tensor V) (T.tensor_start V) (T.tensor_end V) z
  have hproj : ∀ {V : Prestack k} (H : F.obj ((constant 2).obj (op V)) ⊗ Δ[1] ⟶
      (QCTensor V : SSet.{u + 1})) (e : NFin.{u + 1} _⦋1⦌)
      (_ : H ≫ qcProj V = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm e) (z),
      (qcProj V).app _ (homotopyTrace H z) = e := fun {V} H e he z => by
    rw [homotopyTrace, ← SSet.yonedaEquiv_comp, Category.assoc, he, lift_snd_assoc,
      Category.id_comp, Equiv.apply_symm_apply]
  have htriple : ∀ (V : Prestack k) z,
      (qcMonoidal hq V).IsTensorTriple (r V 0 z) (r V 1 z) (t V z) := fun V z =>
    ⟨⟨hproj _ _ (T.projection_proj V 0) z, T.projection_isCoCartesian V 0 z⟩,
      ⟨hproj _ _ (T.projection_proj V 1) z, T.projection_isCoCartesian V 1 z⟩,
      hproj _ _ (T.tensor_proj V) z, T.tensor_isCoCartesian V z⟩
  let v : Edge ((qcPullback p).app _ ((T.evalPair W).app _ c)) ((T.evalPair W').app _ d) :=
    (α.map (T.evalPair W')).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpair (op ⦋0⦌)) c) rfl
  -- the components and the map of the products
  let ε : ∀ i : Fin 2, Edge ((underlyingFunctor f).hom.app _
      ((T.eval W).app _ ((F.map (((constant 2).obj (op W)).inert i)).app _ c)))
      ((T.eval W').app _ ((F.map (((constant 2).obj (op W')).inert i)).app _ d)) :=
    fun i => ((δ i).map (T.eval W')).ofEq (hev _) rfl
  let η : Edge ((underlyingFunctor f).hom.app _
      ((T.eval W).app _ ((F.map (fold 2 W)).app _ c)))
      ((T.eval W').app _ ((F.map (fold 2 W')).app _ d)) :=
    (γ.map (T.eval W')).ofEq (hev _) rfl
  have hsq : ∀ i : Fin 2,
      edgeClass (qcMonoidal hq W') v ≫ edgeClass (qcMonoidal hq W') (r W' i d) =
      edgeClass (qcMonoidal hq W') ((r W i c).map (qcPullback p)) ≫
        edgeClass (qcMonoidal hq W') ((ε i).map (underlying (qcProj W')).ι) := fun i =>
    homMk_square_of_homotopyTrace (T.projection W' i) α v (r W' i d) _ _
      (by rw [T.projection_start]; rfl) rfl
      ((homotopyTrace_whiskerRight _ (T.projection W' i) c).symm.trans
        (congrArg (fun H => homotopyTrace H c) (T.projection_natural p i))).symm
      (by rw [T.projection_end]; exact congrArg (fun e => ((T.eval W').app _ e).1) (hδ i))
  have hsqt : edgeClass (qcMonoidal hq W') v ≫ edgeClass (qcMonoidal hq W') (t W' d) =
      edgeClass (qcMonoidal hq W') ((t W c).map (qcPullback p)) ≫
        edgeClass (qcMonoidal hq W') (η.map (underlying (qcProj W')).ι) :=
    homMk_square_of_homotopyTrace (T.tensor W') α v (t W' d) _ _
      (by rw [T.tensor_start]; rfl) rfl
      ((homotopyTrace_whiskerRight _ (T.tensor W') c).symm.trans
        (congrArg (fun H => homotopyTrace H c) (T.tensor_natural p))).symm
      (by rw [T.tensor_end]; exact congrArg (fun e => ((T.eval W').app _ e).1) hγ)
  have hinv : ∀ i, IsInvertibleEdge (δ i) → IsInvertibleEdge (ε i) := fun i hi =>
    isInvertibleEdge_of_edge_eq (f := (δ i).map (T.eval W')) rfl (hi.map (T.eval W'))
  refine (T.isHomUniversal_entryMap_iff p γ η rfl).1 ?_
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact isHomUniversal_of_isTensorTriple_left f adj (htriple W c) (htriple W' d) v (hsq 0)
      (hsq 1) hsqt hpf ((T.isHomUniversal_entryMap_iff p (δ 0) (ε 0) rfl).2 h₀) (hinv 1 h₁)
  · exact isHomUniversal_of_isTensorTriple_right f adj (htriple W c) (htriple W' d) v (hsq 0)
      (hsq 1) hsqt hpf (hinv 0 h₀) ((T.isHomUniversal_entryMap_iff p (δ 1) (ε 1) rfl).2 h₁)

omit T in
/-- An entry after a map of families. -/
theorem entries_inert {P Q : Fin 2 → Prestack k} (g : ∀ i, Q i ⟶ P i) (i : Fin 2) :
    entries g ≫ (ofFn Q).inert i = (ofFn P).inert i ≫ (constant 1).map (g i).op :=
  (inert_natural (entries g) (i := i) (j := i) rfl fun _ h => Option.some.inj h).symm.trans
    (congrArg (fun x => (ofFn P).inert i ≫ (constant 1).map x.op) (entries_map g i rfl))

/-- The inert maps keep universal arrows of a map of families of two entries. -/
theorem keepsHomUniversal_inert_entries {P Q : Fin 2 → Prestack k} (b : ∀ i, P i ⟶ Q i)
    (i : Fin 2) : KeepsHomUniversal (F.map (entries b)) (entryMap F (b i))
      (F.map ((ofFn Q).inert i)) (F.map ((ofFn P).inert i)) :=
  entries_map b i rfl ▸ T.isEntrywise.keepsHomUniversal_inert (fixesPositions_entries b)
    (i := i) (j := i) rfl

/-- **The projection formula for the fold after two maps of entries.**  If universal arrows of
`entries b` become universal in one entry over `p` and invertible in the other, the fold carries
them to universal ones. -/
theorem keepsHomUniversal_entries_fold {W' W : Prestack k} (p : W' ⟶ W) (hW' : IsPerfectQC W')
    (hW : IsPerfectQC W) {P : Fin 2 → Prestack k} (b : ∀ i, P i ⟶ W) (g : ∀ i, W' ⟶ P i)
    (hg : ∀ i, g i ≫ b i = p) {i₀ i₁ : Fin 2} (hi : i₀ ≠ i₁)
    (h₀ : KeepsHomUniversal (entryMap F (b i₀)) (entryMap F p) (entryMap F (𝟙 W))
      (entryMap F (g i₀)))
    (h₁ : InfinityCat.IsEquivalence (entryMap F (b i₁))) :
    KeepsHomUniversal (F.map (entries b)) (entryMap F p)
      (F.map (collapse (W := W) (A := fun _ : Fin 2 => W) fun _ => 𝟙 W))
      (F.map (collapse g)) := by
  have := T.quasicategory
  have : (mapHomotopyCategory ((truncation 2).map (entryMap F (b i₁)))).IsEquivalence :=
    isEquivalence_hoFunctor_map h₁
  have hcomp : entries b ≫ entries g = (constant 2).map p.op := by
    rw [entries_comp, constant_map_eq_entries]
    exact congrArg entries (funext hg)
  have hfold : entries g ≫ fold 2 W' = collapse g :=
    (entries_collapse g fun _ => 𝟙 W').trans
      (congrArg collapse (funext fun i => Category.id_comp _))
  -- one entry over `p`
  have hK : KeepsHomUniversal (F.map (entries b)) (entryMap F p)
      (F.map ((ofFn fun _ : Fin 2 => W).inert i₀))
      (F.map (entries g ≫ (ofFn fun _ => W').inert i₀)) := by
    have h := KeepsHomUniversal.paste (by rw [← F.map_comp, ← F.map_comp, entries_inert])
      (T.keepsHomUniversal_inert_entries b i₀) h₀
    rw [← F.map_comp, ← F.map_comp, ← entries_inert g i₀, op_id, (constant 1).map_id,
      Category.comp_id] at h
    exact h
  intro c d α hα β hβ
  have e₀ := fun {X Y Z : PointedTuple (Prestack k)} (u : X ⟶ Y) (v : Y ⟶ Z) n x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp u v) n) x
  let α' : Edge ((F.map ((constant 2).map p.op)).app _ c) ((F.map (entries g)).app _ d) :=
    (α.map (F.map (entries g))).ofEq
      ((e₀ _ _ _ c).symm.trans (congrArg (fun u => (F.map u).app _ c) hcomp)) rfl
  let δ : ∀ i : Fin 2, Edge
      ((entryMap F p).app _ ((F.map (((constant 2).obj (op W)).inert i)).app _ c))
      ((F.map (((constant 2).obj (op W')).inert i)).app _ ((F.map (entries g)).app _ d)) := fun i =>
    (α'.map (F.map (((constant 2).obj (op W')).inert i))).ofEq
      ((e₀ _ _ _ c).symm.trans ((congrArg (fun u => (F.map u).app _ c)
        (inert_natural ((constant 2).map p.op) (i := i) (j := i) rfl
          fun _ h => Option.some.inj h).symm).trans (e₀ _ _ _ c))) rfl
  have hu : IsHomUniversal (entryMap F p) (δ i₀) :=
    (hK α hα ((δ i₀).ofEq rfl (e₀ _ _ _ d).symm) (e₀ _ _ _ α.edge).symm).congr rfl rfl
  have hv : IsInvertibleEdge (δ i₁) := by
    have hδ₁ : IsHomUniversal (entryMap F (b i₁))
        ((α.map (F.map ((ofFn P).inert i₁))).ofEq
          ((e₀ _ _ _ c).symm.trans ((congrArg (fun u => (F.map u).app _ c)
            (entries_inert b i₁)).trans (e₀ _ _ _ c))) rfl) :=
      T.keepsHomUniversal_inert_entries b i₁ α hα _ rfl
    refine isInvertibleEdge_of_edge_eq ?_
      (((isInvertibleEdge_iff_isIso_class _).2
        ((isHomUniversal_iff_isIso (f := entryMap F (b i₁)) _).1 hδ₁)).map (entryMap F (g i₁)))
    exact (e₀ _ _ _ α.edge).symm.trans ((congrArg (fun u => (F.map u).app _ α.edge)
      (entries_inert g i₁).symm).trans (e₀ _ _ _ α.edge))
  let γ : Edge ((entryMap F p).app _ ((F.map (fold 2 W)).app _ c))
      ((F.map (fold 2 W')).app _ ((F.map (entries g)).app _ d)) :=
    β.ofEq rfl ((congrArg (fun u => (F.map u).app _ d) hfold.symm).trans (e₀ _ _ _ d))
  refine (T.isHomUniversal_fold p hW' hW α' δ (fun _ => rfl) ?_ γ
    (hβ.trans ((congrArg (fun u => (F.map u).app _ α.edge) hfold.symm).trans
      (e₀ _ _ _ α.edge)))).congr rfl rfl
  revert hi hu hv
  fin_cases i₀ <;> fin_cases i₁ <;> intro hi hu hv
  · exact absurd rfl hi
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hv, hu⟩
  · exact absurd rfl hi

omit T in
/-- A square of one entry with identities on both sides keeps universal arrows. -/
theorem keepsHomUniversal_entryMap_id {W' W : Prestack k} (p : W' ⟶ W) :
    KeepsHomUniversal (entryMap F p) (entryMap F p) (entryMap F (𝟙 W)) (entryMap F (𝟙 W')) := by
  intro c d α hα β hβ
  have hid : ∀ (V : Prestack k), entryMap F (𝟙 V) = 𝟙 _ := fun V => by
    rw [entryMap, op_id, (constant 1).map_id, F.map_id]
  refine hα.congr ?_ ?_
  · rw [hid]; rfl
  · rw [hβ, hid]; rfl

/-- **The projection formula in the first factor.** -/
theorem keepsFoldLeft {W' W : Prestack k} (q : W' ⟶ W) (hW' : IsPerfectQC W')
    (hW : IsPerfectQC W) : KeepsFoldLeft F q :=
  T.keepsHomUniversal_entries_fold q hW' hW (P := ![W', W])
    (pairFamily (P := ![W', W]) (Q := fun _ => W) q (𝟙 W))
    (pairFamily (P := fun _ => W') (Q := ![W', W]) (𝟙 W') q)
    (Fin.forall_fin_two.2 ⟨Category.id_comp q, Category.comp_id q⟩)
    (i₀ := 0) (i₁ := 1) (by decide) (keepsHomUniversal_entryMap_id q)
    (have := T.quasicategory; isEquivalence_of_isIso (entryMap F (𝟙 W)))

/-- **The projection formula in the second factor.** -/
theorem keepsFoldRight {W' W : Prestack k} (q : W' ⟶ W) (hW' : IsPerfectQC W')
    (hW : IsPerfectQC W) : KeepsFoldRight F q :=
  T.keepsHomUniversal_entries_fold q hW' hW (P := ![W, W'])
    (pairFamily (P := ![W, W']) (Q := fun _ => W) (𝟙 W) q)
    (pairFamily (P := fun _ => W') (Q := ![W, W']) q (𝟙 W'))
    (Fin.forall_fin_two.2 ⟨Category.comp_id q, Category.id_comp q⟩)
    (i₀ := 1) (i₁ := 0) (by decide) (keepsHomUniversal_entryMap_id q)
    (have := T.quasicategory; isEquivalence_of_isIso (entryMap F (𝟙 W)))

end DerivedGeometry.Prestack.TupleComparison

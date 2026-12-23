/-
Quantities invariant under changes on the triangulations of one bordism.
-/
import Canon.DefectTQFT.Proofs.PL.FullBordism
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FullBoundary
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Invariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.StarInvariance

/-!
# Invariant quantities on triangulated bordisms

A quantity of triangulations with signs and no degrees that is invariant under changes has one
value on all triangulations of a bordism with the same ordered triangulations of the ends: the
simplices that spoil fullness are starred and full ones are joined by changes that keep the ends.

## Main results

* `FieldTheoryResults.Orbifold.eq_of_isFull`: full triangulations have one value.
* `FieldTheoryResults.Orbifold.eq_of_isChangeInvariant`: all triangulations have one value.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces push)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {α : Sort*}
  {v : ∀ T : TriangulationB W.carrier, (T.Simplex 3 → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → PUnit.{1}) → α}
  (hv : IsChangeInvariant (d := 2) W.orientation v)

include hv in
open Classical in
/-- **Triangulations with full ends have one value.** -/
theorem eq_of_isFull {t t' : BordismTriangulation W τ τ'} (ht : t.IsFull) (ht' : t'.IsFull)
    (h : Fin t.toTriangulation.numVertices → Fin t.toTriangulation.numVertices → PUnit.{1})
    (h' : Fin t'.toTriangulation.numVertices → Fin t'.toTriangulation.numVertices → PUnit.{1}) :
    v t'.toTriangulation t'.sign h' = v t.toTriangulation t.sign h := by
  set S := τ.toTriangulation.sum τ'.toTriangulation
  let ι : Fin S.numVertices → Fin t.toTriangulation.numVertices := ht.toFullEnds.endsVertex
  let ι' : Fin S.numVertices → Fin t'.toTriangulation.numVertices := ht'.toFullEnds.endsVertex
  have hι : Injective ι := ht.toFullEnds.injective_endsVertex
  have hι' : Injective ι' := ht'.toFullEnds.injective_endsVertex
  let φ : Fin t.toTriangulation.numVertices ↪ ℕ := Fin.valEmbedding
  let g : Fin t'.toTriangulation.numVertices → ℕ := Function.extend ι'
    (fun u => (ι u : ℕ)) fun w => t.toTriangulation.numVertices + w
  have hext : ∀ u, g (ι' u) = ι u := fun u => hι'.extend_apply _ _ u
  have hnot : ∀ a, (¬∃ u, ι' u = a) → g a = t.toTriangulation.numVertices + a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  have hg : Injective g := by
    intro a b e
    by_cases ha : ∃ u, ι' u = a
    · obtain ⟨u, rfl⟩ := ha
      by_cases hb : ∃ w, ι' w = b
      · obtain ⟨w, rfl⟩ := hb
        rw [hext, hext] at e
        exact congrArg _ (hι (Fin.ext e))
      · rw [hext, hnot _ hb] at e
        omega
    · by_cases hb : ∃ w, ι' w = b
      · obtain ⟨w, rfl⟩ := hb
        rw [hnot _ ha, hext] at e
        omega
      · rw [hnot _ ha, hnot _ hb] at e
        exact Fin.ext (by omega)
  let φ' : Fin t'.toTriangulation.numVertices ↪ ℕ := ⟨g, hg⟩
  have hbase : ∀ u, φ (ι u) = φ' (ι' u) := fun u => by
    show (ι u : ℕ) = g (ι' u)
    exact (hext u).symm
  -- trivial degrees
  let κ : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hvertex : ∀ u, t.toTriangulation.vertex (ι u) = t'.toTriangulation.vertex (ι' u) := fun u =>
    (ht.toFullEnds.apply_endsVertex (S.complex.vertex u) _ fun w => by
      show (t.toTriangulation.complex.vertex (ι u)).1 (ι w) = (S.complex.vertex u).1 w
      rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
        Pi.single_apply]
      exact (if_congr hι.eq_iff rfl rfl).trans (Pi.single_apply _ _ _).symm).trans
    (ht'.toFullEnds.apply_endsVertex (S.complex.vertex u) _ fun w => by
      show (t'.toTriangulation.complex.vertex (ι' u)).1 (ι' w) = (S.complex.vertex u).1 w
      rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex,
        Pi.single_apply]
      exact (if_congr hι'.eq_iff rfl rfl).trans (Pi.single_apply _ _ _).symm).symm
  obtain ⟨C, C', hC, -, hCb, hCb', hch⟩ := labelledChain_of_fullBoundary κ (m := 2)
    (Y := X.carrier ⊕ Y.carrier) (by norm_num)
    (isLocalDiffeomorph_elimCollar W.isLocalDiffeomorph_inCollar W.isLocalDiffeomorph_outCollar)
    (injective_endsCollar W) (boundary_eq_endsCollar W)
    (isOfClass_sum τ.isOfClass τ'.isOfClass) t.isOfClass t'.isOfClass
    ht.toFullEnds.injective_endsVertex ht'.toFullEnds.injective_endsVertex
    ht.toFullEnds.image_endsVertex_mem_iff ht'.toFullEnds.image_endsVertex_mem_iff
    ht.toFullEnds.apply_endsVertex ht'.toFullEnds.apply_endsVertex φ φ' hbase
    t.isFundamentalCycle t'.isFundamentalCycle (h := ContinuousMap.const W.carrier PUnit.unit)
    (fun _ => Path.refl _) (fun _ => Path.refl _)
    (fun u => ⟨hvertex u, Subsingleton.elim _ _⟩) (fun _ _ _ => Subsingleton.elim _ _)
    (D := fun _ _ => PUnit.unit) (D' := fun _ _ => PUnit.unit)
    (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  set P : Finset ℕ := Finset.univ.image (φ ∘ ι)
  let p : NamedTriangulation W.carrier ℕ := ⟨t.toTriangulation, φ⟩
  let p' : NamedTriangulation W.carrier ℕ := ⟨t'.toTriangulation, φ'⟩
  have hfin := isFiniteComplex_coned (P := (P : Set ℕ)) p.isFiniteComplex_faces
  have happex : ∀ {r : Finset ℕ}, r ∈ apexFaces (coned (P : Set ℕ) p.faces) ↔
      r ∈ p.faces ∧ r ⊆ P := fun {r} => by
    have e : Finset.eraseNone (insert none (r.image some)) = r := by
      ext
      simp
    show _ ∈ coned _ _ ↔ _
    rw [mem_coned, e]
    exact ⟨fun h => ⟨h.1, Finset.coe_subset.1 (h.2 (Finset.mem_insert_self _ _))⟩,
      fun h => ⟨h.1, fun _ => Finset.coe_subset.2 h.2⟩⟩
  have hBV : IsBoundaryVertexSet (m := 2) t.toTriangulation (Finset.univ.image ι) :=
    isBoundaryVertexSet_range (boundary_eq_endsCollar W) ht.toFullEnds.injective_endsVertex
      ht.toFullEnds.image_endsVertex_mem_iff ht.toFullEnds.apply_endsVertex
  have hsupp : ∀ z, InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord z) →
      ∀ i, (z : Fin t.toTriangulation.numVertices → ℝ) i ≠ 0 → ∃ u, ι u = i := by
    rintro z ⟨r, hr, -, hsupp, -⟩ i hi
    have hit : φ i ∈ P := (happex.1 hr).2 (by_contra fun h => hi ((p.coord_name z i).symm.trans
      (hsupp _ h)))
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hit
    exact ⟨u, φ.injective hu⟩
  have hbd : ∀ z, p.T.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔
      InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord z) := fun z => by
    refine (hBV z).trans ⟨fun h => ?_, fun h i hi => ?_⟩
    · obtain ⟨r, hr, hiff, h0, hsum⟩ :=
        (p.inFaces_coord z).exists_support p.isFiniteComplex_faces
      refine ⟨r, happex.2 ⟨hr, fun w hw => ?_⟩, h0, fun w hw => not_not.1 (mt (hiff w).2 hw),
        hsum⟩
      obtain ⟨i, hi⟩ : ∃ i, φ i = w := by
        by_contra hne
        exact (hiff w).1 hw (Function.extend_apply' (f := p.name) _ _ w hne)
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (h i ((p.coord_name z i) ▸ hi.symm ▸ (hiff w).1 hw))
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ u, (congrArg φ hu).trans hi⟩
    · obtain ⟨u, rfl⟩ := hsupp z h i hi
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hlinks : SphereLinks none (2 + 1 + 1) (coned (P : Set ℕ) p.faces) := by
    have h := sphereLinks_coned_rename t.isOfClass hBV φ
    rwa [Finset.image_image] at h
  have hnone : {none} ∈ coned (P : Set ℕ) p.faces :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simp⟩
  have hflat : IsFlatOff none (coned (P : Set ℕ) p.faces)
      (fun _ _ => PUnit.unit : Option ℕ → Option ℕ → PUnit.{1}) :=
    fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch hfin hlinks hnone base_coned.symm base_coned.symm (isTopCycle_coe hC) hflat hbd ?_ ?_
    t.isFundamentalCycle ?_ t'.isFundamentalCycle ?_) ?_)
  · exact congrArg (v t'.toTriangulation t'.sign) (Subsingleton.elim _ _)
  · -- the two triangulations are equal on the ends
    intro z z' hz e
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    let y : Fin S.numVertices → ℝ := fun u => (z : Fin t.toTriangulation.numVertices → ℝ) (ι u)
    have hy : ∀ u, 0 ≤ y u := fun u => hzs.1.1 _
    have hsum : ∑ u, y u = 1 := by
      refine Eq.trans ?_ hzs.1.2
      show ∑ u, (z : Fin t.toTriangulation.numVertices → ℝ) (ι u) = _
      rw [← Finset.sum_image (f := (z : Fin t.toTriangulation.numVertices → ℝ)) hι.injOn]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by_contra fun h => hi ?_
      obtain ⟨u, rfl⟩ := hsupp z hz i h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    set r := Finset.univ.filter fun u => y u ≠ 0
    have hr : r ∈ S.faces := (ht.toFullEnds.image_endsVertex_mem_iff r).1 <|
      t.toTriangulation.down_closed s hs _
        (Finset.image_subset_iff.2 fun u hu => by_contra fun h =>
          (Finset.mem_filter.1 hu).2 (hzs.2 _ h))
        (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.2 fun h0 => by
          have : ∀ u, y u = 0 := fun u => by_contra fun hu =>
            Finset.notMem_empty u (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
          simp [this] at hsum) _)
    let y' : S.complex.stdRealization :=
      ⟨y, mem_iUnion₂.2 ⟨r, hr, ⟨hy, hsum⟩, fun u hu => by simpa [r] using hu⟩⟩
    exact (ht.toFullEnds.apply_endsVertex y' z fun u => rfl).trans
      (ht'.toFullEnds.apply_endsVertex y' z' fun u => by
        show _ = (z : Fin t.toTriangulation.numVertices → ℝ) (ι u)
        exact (p'.coord_name z' _).symm.trans ((congrArg _ (hbase u).symm).trans
          ((congrFun e.symm _).trans (p.coord_name z _)))).symm
  · -- the same order on the edges of the ends
    intro i j i' j' hi hj hB hij
    obtain ⟨hface, hsub⟩ := happex.1 hB
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hsub (Finset.mem_insert_self _ _))
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain rfl := φ.injective hu
    obtain rfl := φ.injective hw
    obtain rfl := φ'.injective ((hbase u).symm.trans hi)
    obtain rfl := φ'.injective ((hbase w).symm.trans hj)
    have huw : ({u, w} : Finset _) ∈ S.faces := (ht.toFullEnds.image_endsVertex_mem_iff _).1 <| by
      obtain ⟨r, hr, he⟩ := hface
      have he' : r.image φ = ({ι u, ι w} : Finset _).image φ :=
        (show r.image φ = _ from he).trans (by rw [Finset.image_insert, Finset.image_singleton])
      obtain rfl := Finset.image_injective φ.injective he'
      show ({u, w} : Finset (Fin S.numVertices)).image ι ∈ t.toTriangulation.faces
      rw [Finset.image_insert, Finset.image_singleton]
      exact hr.resolve_left (Finset.insert_nonempty _ _).ne_empty
    rcases (τ.toTriangulation.mem_sum_faces τ'.toTriangulation).1 huw with
      ⟨r, hr, er⟩ | ⟨r, hr, er⟩
    all_goals
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (er.symm ▸ Finset.mem_insert_self u {w})
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
        (er.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · simp only [ι, ι', FullEndsTriangulation.endsVertex_castAdd] at hij ⊢
      exact ht'.toFullEnds.strictMono₀ (ht.toFullEnds.strictMono₀.lt_iff_lt.1 hij)
    · simp only [ι, ι', FullEndsTriangulation.endsVertex_natAdd] at hij ⊢
      exact ht'.toFullEnds.strictMono₁ (ht.toFullEnds.strictMono₁.lt_iff_lt.1 hij)
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun hCb' f)
  · exact congrArg (v t.toTriangulation t.sign) (Subsingleton.elim _ _)

include hv in
open Classical in
/-- A triangulation has the value of one with full ends. -/
theorem exists_isFull_eq (t : BordismTriangulation W τ τ')
    (h : Fin t.toTriangulation.numVertices → Fin t.toTriangulation.numVertices → PUnit.{1}) :
    ∃ t' : BordismTriangulation W τ τ', t'.IsFull ∧
      v t'.toTriangulation t'.sign (fun _ _ => PUnit.unit) = v t.toTriangulation t.sign h := by
  -- the simplices that spoil fullness
  let bad : ∀ σ : BordismTriangulation W τ τ', Set (Finset (Fin σ.toTriangulation.numVertices)) :=
    fun σ => {s | s ∈ σ.toTriangulation.faces ∧ (∀ a ∈ s, {a} ∈ σ.endFaces) ∧ s ∉ σ.endFaces}
  obtain ⟨k, hk⟩ : ∃ k, (bad t).ncard = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing t with
  | _ k ih =>
  by_cases hbad : bad t = ∅
  · refine ⟨t, ⟨?_, ?_, t.inVertex_ne_outVertex, ?_⟩,
      congrArg (v t.toTriangulation t.sign) (Subsingleton.elim _ _)⟩
    all_goals
      have hgood : ∀ s ∈ t.toTriangulation.faces, (∀ a ∈ s, {a} ∈ t.endFaces) → s ∈ t.endFaces :=
        fun s hs hv => by_contra fun h => Set.eq_empty_iff_forall_notMem.1 hbad s ⟨hs, hv, h⟩
    · intro s hs
      rcases hgood _ hs fun a ha => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
        exact Or.inl ⟨{c}, τ.toTriangulation.singleton_mem c, Finset.image_singleton ..⟩ with
        ⟨r, hr, e⟩ | ⟨r, -, e⟩
      · exact Finset.image_injective t.strictMono_inVertex.injective e ▸ hr
      · obtain ⟨a, ha⟩ := Finset.image_nonempty.1 (t.toTriangulation.nonempty_of_mem _ hs)
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1
          ((show r.image t.outVertex = s.image t.inVertex from e).symm ▸
            Finset.mem_image_of_mem t.inVertex ha)
        exact absurd hb.symm (t.inVertex_ne_outVertex a b)
    · intro s hs
      rcases hgood _ hs fun a ha => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
        exact Or.inr ⟨{c}, τ'.toTriangulation.singleton_mem c, Finset.image_singleton ..⟩ with
        ⟨r, -, e⟩ | ⟨r, hr, e⟩
      · obtain ⟨b, hb⟩ := Finset.image_nonempty.1 (t.toTriangulation.nonempty_of_mem _ hs)
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1
          ((show r.image t.inVertex = s.image t.outVertex from e).symm ▸
            Finset.mem_image_of_mem t.outVertex hb)
        exact absurd ha (t.inVertex_ne_outVertex a b)
      · exact Finset.image_injective t.strictMono_outVertex.injective e ▸ hr
    · intro a b hab
      rcases hgood _ hab fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Or.inl ⟨{a}, τ.toTriangulation.singleton_mem a, Finset.image_singleton ..⟩
        · exact Finset.mem_singleton.1 hc ▸
            Or.inr ⟨{b}, τ'.toTriangulation.singleton_mem b, Finset.image_singleton ..⟩ with
        ⟨r, -, e⟩ | ⟨r, -, e⟩
      · obtain ⟨a', -, h'⟩ := Finset.mem_image.1
          ((show r.image t.inVertex = {t.inVertex a, t.outVertex b} from e).symm ▸
            Finset.mem_insert_of_mem (Finset.mem_singleton_self (t.outVertex b)))
        exact t.inVertex_ne_outVertex a' b h'
      · obtain ⟨b', -, h'⟩ := Finset.mem_image.1
          ((show r.image t.outVertex = {t.inVertex a, t.outVertex b} from e).symm ▸
            Finset.mem_insert_self (t.inVertex a) _)
        exact t.inVertex_ne_outVertex a b' h'.symm
  obtain ⟨f, hf, hfv, hend⟩ := Set.nonempty_iff_ne_empty.2 hbad
  have h2 : 1 < f.card := by
    by_contra hc
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (not_lt.1 hc) (t.toTriangulation.nonempty_of_mem f hf).card_pos)
    exact hend (hfv a (Finset.mem_singleton_self a))
  set t₁ := t.starred f hf h2 hend
  -- starring keeps the value
  have hflat : ∀ {n : ℕ} (g : Fin n → Fin n → PUnit.{1}) (s : Finset (Fin n)),
      StateSum.IsFlatOn g (s : Set _) := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  obtain ⟨ε₁, hε₁, hval⟩ := hv.exists_eq_starTriangulation (by norm_num) t.isOfClass
    t.isBoundarySet_endFaces hf h2 hend t.isFundamentalCycle h (fun s _ => hflat h s)
    (fun _ _ => PUnit.unit) (fun s _ => hflat _ s) fun _ _ _ _ => Subsingleton.elim _ _
  have hsign : v t₁.toTriangulation t₁.sign (fun _ _ => PUnit.unit) =
      v t.toTriangulation t.sign h := by
    rw [t₁.sign_eq hε₁]
    exact hval
  have hlt : (bad t₁).ncard < k := by
    have hfin : (bad t).Finite := Set.toFinite _
    refine lt_of_le_of_lt ?_ (hk ▸ Set.ncard_sdiff_singleton_lt_of_mem
      (show f ∈ bad t from ⟨hf, hfv, hend⟩) hfin)
    have hlast : ∀ s ∈ bad t₁, Fin.last _ ∉ s := fun s hs hl => by
      obtain ⟨u, -, e⟩ := t.endFaces_starred f hf h2 hend ▸ hs.2.1 _ hl
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1
        ((show u.image Fin.castSucc = {Fin.last _} from e).symm ▸ Finset.mem_singleton_self _)
      exact Fin.castSucc_ne_last i hi
    refine Set.ncard_le_ncard_of_injOn oldPart (fun s hs => ?_) (fun s hs s' hs' e => ?_)
      hfin.sdiff
    · have hl := hlast s hs
      obtain ⟨hne, hft, hm⟩ := (mem_starComplex (hf := hf) (h2 := h2)).1 hs.1
      split_ifs at hm with hl'
      · exact absurd hl' hl
      refine ⟨⟨hm.resolve_left ?_, fun a ha => ?_, fun h => hs.2.2 ?_⟩, fun h => hft ?_⟩
      · exact (Finset.image_nonempty.1 (show ((oldPart s).image Fin.castSucc).Nonempty by
          rwa [image_oldPart hl])).ne_empty
      · obtain ⟨u, hu, e⟩ := t.endFaces_starred f hf h2 hend ▸ hs.2.1 _ (mem_oldPart.1 ha)
        exact Finset.image_injective (Fin.castSucc_injective _)
          (e.trans (Finset.image_singleton ..).symm) ▸ hu
      · rw [t.endFaces_starred]
        exact ⟨_, h, image_oldPart hl⟩
      · exact (Set.mem_singleton_iff.1 h).ge
    · rw [← image_oldPart (hlast s hs), ← image_oldPart (hlast s' hs'), e]
  obtain ⟨t', hfull, he⟩ := ih _ hlt t₁ (fun _ _ => PUnit.unit) rfl
  exact ⟨t', hfull, he.trans hsign⟩

include hv in
/-- **All triangulations of a bordism with given ends have one value.** -/
theorem eq_of_isChangeInvariant (t t' : BordismTriangulation W τ τ')
    (h : Fin t.toTriangulation.numVertices → Fin t.toTriangulation.numVertices → PUnit.{1})
    (h' : Fin t'.toTriangulation.numVertices → Fin t'.toTriangulation.numVertices → PUnit.{1}) :
    v t'.toTriangulation t'.sign h' = v t.toTriangulation t.sign h := by
  obtain ⟨a, ha, ea⟩ := exists_isFull_eq hv t h
  obtain ⟨b, hb, eb⟩ := exists_isFull_eq hv t' h'
  rw [← ea, ← eb]
  exact eq_of_isFull hv ha hb _ _

end FieldTheoryResults.Orbifold

end

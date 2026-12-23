/-
Partners of balanced diagrams from hat groups of their capped diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.CappedBridge
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.FiniteHatOrbit
import Canon.Lemmas.FloerApplications.Sutured.RealisedDomains
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.Sutured.CappedDiagram.Pullback
import Canon.Lemmas.Sutured.Orientations.Nonempty
import Canon.Sutured.Floer.Proofs.LinkedPartners

/-!
# Partners through cappings

Every system of a capped diagram gives one on the diagram, and every system on a diagram is
matched on linked generators by one that comes from a capped system; one system need not do for
all generators, as cappings join the parts of a disconnected surface.  Once this holds, two
diagrams with as many circles have linked partners as soon as some cappings of them, around any
compact sets, have hat partners.  Two diagrams with one surface in the manifold have cappings
with one closed surface, on which the circles of both are families of based diagrams with the
same basepoint.

## Main definitions

* `FarFloer.Based.HasSystemTransfer`: systems pass between diagrams and their cappings.
* `FarFloer.Based.cappingOfSubset`: a capping around a smaller set.

## Main results

* `FarFloer.Based.hasLinkedPartners_of_capped_of_pos`, `FarFloer.Based.hasLinkedPartners_of_capped`:
  linked partners from cappings.
* `FarFloer.Based.exists_capped_pair`: two diagrams with one surface on one closed surface.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Systems on a balanced diagram and on its capped diagram correspond: every capped system gives
one on the diagram, and every system on the diagram is matched on linked generators by one that
comes from a capped system, when the domains of all classes of the diagram are realised inside
the compact set of the capping, with the same groups at paths at which finitely many orbits of the
capped diagram are counted: signed counts of infinitely many orbits are junk values. -/
def HasSystemTransfer (γ : SuturedManifold o) : Prop :=
  ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (h : 0 < D.size),
    D.IsAdmissible → IsCompact K →
    (∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal) →
    (∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions) →
    FarFloer.Sutured.RealisesDomains D K →
    ∀ A : AnalyticData (cappedDiagram C h), (∀ J : T.Path, A.IsPath (C.pushPath J.1)) →
      (∀ (or : T.Orientations) (x : D.Generator), ∃ (or₁ : T.Orientations) (o' : Systems A),
          FarFloer.Sutured.AgreeOnLinked or₁ or x ∧
          ∀ (J : T.Path) J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
            (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
            Nonempty (T.homology J or₁ univ ≃+ hatGroup o' J₁)) ∧
        ∀ o' : Systems A, ∃ or : T.Orientations, ∀ (J : T.Path) J₁,
          EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
            (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
            Nonempty (T.homology J or univ ≃+ hatGroup o' J₁)

/-- Coherent systems exist on all data of a based diagram. -/
theorem nonempty_systems {B : BasedDiagram} (A : AnalyticData B) : Nonempty (Systems A) := by
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori B.isCurveFamily_lower B.isCurveFamily_upper
    B.transverse (fun k => contMDiff_circle_angle (B.lower_isSmoothEmbedding k))
    fun k => contMDiff_circle_angle (B.upper_isSmoothEmbedding k)
  exact Orientation.nonempty_coherentOrientation hF fun _ hJ => isTamedPath_of_isPath hJ

/-- A capping around a compact set seen as one around a smaller set. -/
@[reducible] def cappingOfSubset {D : BalancedDiagram γ} {K K' : Set D.Surface} (C : D.Capping K)
    (h : K' ⊆ K) : D.Capping K' where
  Closed := C.Closed
  map := C.map
  isCapOff :=
    { subset_source := (union_subset_union_left _ h).trans C.isCapOff.subset_source
      isCompact_closure := C.isCapOff.isCompact_closure
      mdifferentiableOn := C.isCapOff.mdifferentiableOn
      mdifferentiableOn_symm := C.isCapOff.mdifferentiableOn_symm
      isConnected_compl := C.isCapOff.isConnected_compl
      interior_compl_nonempty := C.isCapOff.interior_compl_nonempty }
  base := C.base
  base_notMem := C.base_notMem

/-- **Linked partners from cappings of diagrams with circles.**  Diagrams, cappings of which
around any compact sets have hat partners, have linked partners. -/
theorem hasLinkedPartners_of_capped_of_pos (htrans : HasSystemTransfer γ)
    {D D' : BalancedDiagram γ} (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) [Nonempty D.Surface]
    (hs : 0 < D.size) (hs' : 0 < D'.size)
    (hcap : ∀ [Nonempty D'.Surface] {K : Set D.Surface} (_ : IsCompact K)
      {K₁ : Set D'.Surface} (_ : IsCompact K₁),
      ∃ (C : D.Capping K) (C' : D'.Capping K₁),
        HasHatPartners (cappedDiagram C hs) (cappedDiagram C' hs')) :
    Sutured.HasLinkedPartners D D' := by
  intro hne' T'
  have hne : Nonempty D.Surface := inferInstance
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨K₀, hK₀, hV₀, hout₀⟩ := D.exists_compact_inner T
  obtain ⟨K₀', hK₀', hV₀', hout₀'⟩ := D'.exists_compact_inner T'
  obtain ⟨L, hL, hreal⟩ := Sutured.exists_compact_realisesDomains T
  obtain ⟨L', hL', hreal'⟩ := Sutured.exists_compact_realisesDomains T'
  have hK : IsCompact (K₀ ∪ L) := hK₀.union hL
  have hK' : IsCompact (K₀' ∪ L') := hK₀'.union hL'
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K₀ ∪ L) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hV₀ x ⟨a, ha, fun hm => hna (Or.inl hm)⟩
  have hV' : ∀ x : D'.SymProduct, (∃ a ∈ points x, a ∉ K₀' ∪ L') → x ∈ T'.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hV₀' x ⟨a, ha, fun hm => hna (Or.inl hm)⟩
  have hout := fun p (hp : p ∉ K₀ ∪ L) => hout₀ p fun hm => hp (Or.inl hm)
  have hout' := fun p (hp : p ∉ K₀' ∪ L') => hout₀' p fun hm => hp (Or.inl hm)
  obtain ⟨C, C', hsame⟩ := hcap hK hK'
  obtain ⟨A, hA, -, hgen⟩ := exists_cappedData C hK hV hs
  obtain ⟨A', hA', -, hgen'⟩ := exists_cappedData C' hK' hV' hs'
  obtain ⟨hto', hfrom'⟩ := htrans D' C' T' hs' hD' hK' hV' hout'
    (hreal'.mono subset_union_right) A' hA'
  obtain ⟨-, hfrom⟩ := htrans D C T hs hD hK hV hout (hreal.mono subset_union_right) A hA
  have hand : ∀ {B : BasedDiagram} (A : AnalyticData B) {P Q : _ → Prop},
      A.HoldsForGenericPath P → A.HoldsForGenericPath Q →
        A.HoldsForGenericPath fun J => P J ∧ Q J := fun A P Q h₁ h₂ => by
    obtain ⟨U, hU, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
      (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨h₂, h₁⟩)
    exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  have hp : (2 : ENNReal) < 4 := Orientation.two_lt_four
  have hp' : (4 : ENNReal) ≠ ⊤ := Orientation.four_ne_top
  have hfin : ∀ {B : BasedDiagram} (A : AnalyticData B), B.IsAdmissible →
      A.HoldsForGenericPath fun J => A.IsPath J ∧ ∀ x y, Finite (Signs.HatOrbit (D := B) J x y) :=
    fun A hB => (A.holdsForGenericPath_isHatRegular hp hp').and_isPath.mono fun J hJ =>
      ⟨hJ.2, fun _ _ => Signs.finite_hatOrbit A hp hp' hB hJ.2 hJ.1 _ _⟩
  -- a capped system pairs a system on the second diagram with one on the first
  have key : ∀ (oC' : Systems A') (or₁ : T'.Orientations),
      (∀ (J : T'.Path) J₁, EqOn J₁ (C'.pushPath J.1) (Icc 0 1) → A'.IsPath J₁ →
        (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C' hs') J₁ x y)) →
        Nonempty (T'.homology J or₁ univ ≃+ hatGroup oC' J₁)) →
      Sutured.HasPartnerOn D or₁ := fun oC' or₁ hcap' => by
    obtain ⟨oC, hiso⟩ := hsame A A' oC'
    obtain ⟨or, hcap⟩ := hfrom oC
    refine ⟨hne, T, or, hgen' _ _ (hand A' hiso (hfin A' (isAdmissible_cappedDiagram C' hs' hD')))
      fun J' J₁' he' ⟨hJ₁', hq', hf'⟩ => ?_⟩
    refine hgen _ _ (hand A hJ₁' (hfin A (isAdmissible_cappedDiagram C hs hD)))
      fun J J₁ he ⟨⟨u⟩, hq, hf⟩ => ?_
    obtain ⟨v'⟩ := hcap' J' J₁' he' hq' hf'
    obtain ⟨v⟩ := hcap J J₁ he hq hf
    exact ⟨(v'.trans u).trans v.symm⟩
  refine ⟨?_, fun or' x => ?_⟩
  · obtain ⟨oC'⟩ := nonempty_systems A'
    obtain ⟨or₁, hcap'⟩ := hfrom' oC'
    exact ⟨or₁, key oC' or₁ hcap'⟩
  · obtain ⟨or₁, oC', hag, hcap'⟩ := hto' or' x
    exact ⟨or₁, hag, key oC' or₁ hcap'⟩

/-- **Linked partners from cappings.**  Diagrams with as many circles, cappings of which around
any compact sets have hat partners, have linked partners. -/
theorem hasLinkedPartners_of_capped (htrans : HasSystemTransfer γ) {D D' : BalancedDiagram γ}
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (hsz : D'.size = D.size)
    (hne : Nonempty D'.Surface → Nonempty D.Surface)
    (hcap : ∀ [Nonempty D.Surface] [Nonempty D'.Surface] {K : Set D.Surface} (_ : IsCompact K)
      {K₁ : Set D'.Surface} (_ : IsCompact K₁) (hs : 0 < D.size) (hs' : 0 < D'.size),
      ∃ (C : D.Capping K) (C' : D'.Capping K₁),
        HasHatPartners (cappedDiagram C hs) (cappedDiagram C' hs')) :
    Sutured.HasLinkedPartners D D' := by
  intro hne' T'
  have : Nonempty D.Surface := hne hne'
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact Sutured.hasLinkedPartners_of_homology_int
      (fun _ J or => Sutured.nonempty_homology_equiv_int_of_size_eq_zero hs J or)
      (fun _ J or => Sutured.nonempty_homology_equiv_int_of_size_eq_zero (hsz.trans hs) J or) T'
  · exact hasLinkedPartners_of_capped_of_pos htrans hD hD' hs (hsz.symm ▸ hs)
      (fun hK _ hK₁ => hcap hK hK₁ _ _) T'

/-- **Two diagrams with one surface on one closed surface.**  A capping of the second around a
large set carries the circles of the first as families with its basepoint, and the diagram of
these is admissible and diffeomorphic to a capping of the first. -/
theorem exists_capped_pair {D D' : BalancedDiagram γ} [Nonempty D.Surface] [Nonempty D'.Surface]
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (hrange : range D'.inclusion = range D.inclusion) (hsz : D'.size = D.size)
    (hD : D.IsAdmissible) {K₀ : Set D'.Surface} (hK₀ : IsCompact K₀)
    (hcirc : ∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ K₀) {K : Set D.Surface}
    (hK : IsCompact K) {K₁ : Set D'.Surface} (hK₁ : IsCompact K₁) (hs : 0 < D.size)
    (hs' : 0 < D'.size) :
    ∃ (C : D.Capping K) (C' : D'.Capping (K₀ ∪ (K₁ ∪ e '' K)))
      (hfa : Isotopy.IsDiagramFamily (cappedDiagram C' hs')
        fun i => C'.map ∘ e ∘ D.lower (Fin.cast hsz i))
      (hfc : Isotopy.IsDiagramFamily (cappedDiagram C' hs')
        fun i => C'.map ∘ e ∘ D.upper (Fin.cast hsz i))
      (hx : CurveFamily.Crosses (fun i => C'.map ∘ e ∘ D.lower (Fin.cast hsz i))
        fun i => C'.map ∘ e ∘ D.upper (Fin.cast hsz i))
      (g : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed),
      (cappedDiagram C hs).IsAdmissible ∧ (Isotopy.withCircles hfa hfc hx).IsAdmissible ∧
        (cappedDiagram C hs).IsPointedDiffeomorphism (Isotopy.withCircles hfa hfc hx) g := by
  have hK₂ : IsCompact (K₀ ∪ (K₁ ∪ e '' K)) := hK₀.union (hK₁.union (hK.image e.continuous))
  obtain ⟨C'⟩ := D'.exists_capping hK₂
  obtain ⟨C₀, f, hdet, hbase, hlow, hupp, -⟩ := BalancedDiagram.exists_capping_of_range_eq e he
    hrange hK₂ (fun i => (hcirc i).trans subset_union_left) C'
  let C : D.Capping K := cappingOfSubset C₀ fun x hx => Or.inr (Or.inr (mem_image_of_mem e hx))
  set g : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed := f.symm
  have hg : IsOrientationPreservingOn g univ := fun x _ => BP.det_mfderiv_symm_pos f hdet x
  set B := cappedDiagram C hs
  set B' := cappedDiagram C' hs'
  have hB : B.IsAdmissible := isAdmissible_cappedDiagram C hs hD
  have hback : ∀ A : Set C'.Closed, g '' (f '' A) = A := fun A => by
    show f.symm '' (f '' A) = A
    rw [image_image]
    simp
  have hgl : ∀ i, range (g ∘ C.lower i) = range (C'.map ∘ e ∘ D.lower i) := fun i =>
    (range_comp g _).trans ((congrArg (g '' ·) (hlow i)).trans (hback _))
  have hgu : ∀ i, range (g ∘ C.upper i) = range (C'.map ∘ e ∘ D.upper i) := fun i =>
    (range_comp g _).trans ((congrArg (g '' ·) (hupp i)).trans (hback _))
  have hgb : g C.base = C'.base := by
    show f.symm C₀.base = C'.base
    rw [← hbase, f.symm_apply_apply]
  -- the circles of the first diagram on the surface of the second
  set a : Fin D'.size → Circle → C'.Closed := fun i => C'.map ∘ e ∘ D.lower (Fin.cast hsz i)
  set c : Fin D'.size → Circle → C'.Closed := fun i => C'.map ∘ e ∘ D.upper (Fin.cast hsz i)
  have hsrc : ∀ {c₀ : Fin D.size → Circle → D.Surface},
      (∀ i, range (e ∘ c₀ i) ⊆ K₀) → ∀ i, range (e ∘ c₀ i) ⊆ C'.map.source :=
    fun h i => ((h i).trans subset_union_left).trans C'.subset_source
  have hset : ∀ (c₀ : Fin D.size → Circle → D.Surface) (c₁ : Fin D.size → Circle → C.Closed),
      (∀ i, range (g ∘ c₁ i) = range (C'.map ∘ e ∘ c₀ i)) →
      Manifold3.circleSet (fun i => C'.map ∘ e ∘ c₀ (Fin.cast hsz i)) =
        Manifold3.circleSet fun i => g ∘ c₁ i := fun c₀ c₁ h =>
    ((finCongr hsz).surjective.iUnion_comp fun i => range (C'.map ∘ e ∘ c₀ i)).trans
      (iUnion_congr fun i => (h i).symm)
  have hw : range B'.w = {C'.base} := by simp [B', cappedDiagram]
  have hwg : range (g ∘ B.w) = range B'.w := by
    rw [hw, range_comp]
    simp [B, cappedDiagram, hgb]
  -- such circles form a family with the basepoint
  have hfam : ∀ (c₀ : Fin D.size → Circle → D.Surface) (c₁ : Fin D.size → Circle → C.Closed),
      (∀ i, range (g ∘ c₁ i) = range (C'.map ∘ e ∘ c₀ i)) →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₀ i)) →
      (∀ i, range (e ∘ c₀ i) ⊆ K₀) →
      (Pairwise fun i j => Disjoint (range (c₁ i)) (range (c₁ j))) →
      (∀ m, B.w m ∉ Manifold3.circleSet c₁) →
      (∀ p ∉ ⋃ i, range (c₁ i), ∃! m, B.w m ∈ connectedComponentIn (⋃ i, range (c₁ i))ᶜ p) →
      Isotopy.IsDiagramFamily B' fun i => C'.map ∘ e ∘ c₀ (Fin.cast hsz i) := by
    intro c₀ c₁ h hemb hK' hdis hnot hcomp
    refine ⟨fun i => C'.isCapOff.isSmoothEmbedding_comp ((hemb _).diffeomorph_comp e)
      (hsrc hK' _), fun i j hij => ?_, fun m => ?_, fun p hp => ?_⟩
    · show Disjoint (range (C'.map ∘ e ∘ c₀ (Fin.cast hsz i)))
        (range (C'.map ∘ e ∘ c₀ (Fin.cast hsz j)))
      rw [← h, ← h, range_comp, range_comp]
      exact disjoint_image_of_injective g.injective
        (hdis fun he => hij (Fin.cast_injective _ he))
    · rw [hset c₀ c₁ h]
      show ![C'.base] m ∉ _
      rw [Matrix.cons_val_fin_one, ← hgb]
      intro hm
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
      exact hnot 0 (mem_iUnion.2 ⟨i, u, (g.injective hu).trans (by simp [B])⟩)
    · rw [hset c₀ c₁ h] at hp ⊢
      obtain ⟨m, hm, -⟩ := B.existsUnique_pushforward g hcomp p hp
      refine ⟨m, ?_, fun m' _ => Subsingleton.elim _ _⟩
      have hm' : (g ∘ B.w) m = B'.w m := by simp [B, B', cappedDiagram, hgb]
      rwa [hm'] at hm
  have hfa : Isotopy.IsDiagramFamily B' a := hfam D.lower C.lower hgl D.lower_isSmoothEmbedding
    (fun i => subset_union_left.trans (hcirc i)) C.lower_disjoint
    (fun m hm => B.w_notMem m (Or.inl hm)) B.lower_component
  have hfc : Isotopy.IsDiagramFamily B' c := hfam D.upper C.upper hgu D.upper_isSmoothEmbedding
    (fun i => subset_union_right.trans (hcirc i)) C.upper_disjoint
    (fun m hm => B.w_notMem m (Or.inr hm)) B.upper_component
  have hx : CurveFamily.Crosses a c := fun i j s t hst => by
    have hmemi := hsrc (fun k => subset_union_left.trans (hcirc k)) (Fin.cast hsz i)
    have hmemj := hsrc (fun k => subset_union_right.trans (hcirc k)) (Fin.cast hsz j)
    have he' := C'.map.injOn (hmemi (mem_range_self s)) (hmemj (mem_range_self t)) hst
    exact C'.isCapOff.transverse_comp
      ((D.lower_isSmoothEmbedding (Fin.cast hsz i)).diffeomorph_comp e).contMDiff
      ((D.upper_isSmoothEmbedding (Fin.cast hsz j)).diffeomorph_comp e).contMDiff
      (hmemi (mem_range_self s)) he'
      (MOV.crosses_comp e (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
        (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse _ _ s t he')
  have hrl : range (fun i => range (g ∘ C.lower i)) = range (range ∘ a) := by
    rw [show (fun i => range (g ∘ C.lower i)) = fun i => range (C'.map ∘ e ∘ D.lower i) from
      funext hgl]
    exact ((finCongr hsz).surjective.range_comp fun i => range (C'.map ∘ e ∘ D.lower i)).symm
  have hru : range (fun i => range (g ∘ C.upper i)) = range (range ∘ c) := by
    rw [show (fun i => range (g ∘ C.upper i)) = fun i => range (C'.map ∘ e ∘ D.upper i) from
      funext hgu]
    exact ((finCongr hsz).surjective.range_comp fun i => range (C'.map ∘ e ∘ D.upper i)).symm
  have hadm : (Isotopy.withCircles hfa hfc hx).IsAdmissible := by
    have hp := B.isAdmissible_pushforward g hg hB
    have ha : Manifold3.circleSet a = Manifold3.circleSet fun i => g ∘ C.lower i :=
      hset _ _ hgl
    have hc : Manifold3.circleSet c = Manifold3.circleSet fun i => g ∘ C.upper i :=
      hset _ _ hgu
    intro φ hφ hpos y hy
    change Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet c)
      (range B'.w) φ at hφ
    change ∀ z ∈ univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet c), 0 ≤ φ z at hpos
    change y ∈ univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet c) at hy
    rw [ha, hc, ← hwg] at hφ
    rw [ha, hc] at hpos hy
    exact hp φ hφ hpos y hy
  refine ⟨C, C', hfa, hfc, hx, g, hB, hadm, hg, hrl, hru, ?_⟩
  show g '' range B.w = range B'.w
  rw [← range_comp, hwg]

end FarFloer.Based

end

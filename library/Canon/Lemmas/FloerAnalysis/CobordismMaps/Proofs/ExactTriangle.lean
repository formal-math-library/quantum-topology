/-
The exact triangle of maps that are the triangle maps of the tops.
-/
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeFilling
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Exact
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TriangleCorners
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.TriangleEmbeddings
import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SmallModels
import Canon.Lemmas.FloerAnalysis.SURG.TrivialFilling
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleEndsAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# Exactness of the two-handle maps of a surgery triangle

Every framed knot has, in its manifold and in those of its dual tubes, the embedded pairs of a
model of the surgery triangle.  So maps of based cobordisms which, for generic choices in these
models, are the triangle maps of the two tops form an exact sequence at each corner of every
surgery triangle.  The theorem on triangles and the linearised equation are proved, so the only
hypotheses besides the systems are that, near the complex structure, generic paths of an
embedded pair are generic for its diagram, and the identification of the maps.

## Main definitions

* `FloerAnalysis.TwoHandle.AreTopMaps`: two maps are the maps of the tops for given choices.
* `FloerAnalysis.TwoHandle.IsTopMapPair`: they are so for generic choices in every such model.

## Main results

* `FloerAnalysis.TwoHandle.exact_of_isTopMapPair`: exactness at one corner.
* `FloerAnalysis.TwoHandle.exact_triangle_of_isTopMapPair`: exactness at the three corners.
-/

open scoped Manifold ContDiff Polynomial DirectSum ENNReal Topology
open HeegaardFloer Set Function Manifold3 FloerAnalysis.Surgery

noncomputable section

namespace FloerAnalysis

/-- Two properties of paths and families, each generic, hold generically together. -/
theorem MultiAnalyticData.holdsForGenericTriangleFamilies_and {M : MultiDiagram 4}
    (Δ : MultiAnalyticData M)
    {P P' : (Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop}
    (h : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => P J L)
    (h' : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => P' J L) :
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => P J L ∧ P' J L := by
  obtain ⟨S, hS, hP⟩ := h
  obtain ⟨S', hS', hP'⟩ := h'
  refine ⟨fun i j J => S i j J ∧ S' i j J ∧ ∀ hij : i < j, (Δ.pairData i j hij.ne).IsPath J,
    fun i j hij => ?_, fun J hJ => ?_⟩
  · have hpath : (Δ.pairData i j hij.ne).HoldsForGenericPath fun J =>
        ∀ hij : i < j, (Δ.pairData i j hij.ne).IsPath J :=
      ⟨univ, IsGδ.univ, dense_univ, fun J _ _ => J.2.1⟩
    obtain ⟨U, hU, hUd, hUP⟩ :=
      (Δ.pairData i j hij.ne).toNearlySymmetricData.holdsForGenericPath_forall
        (P := fun b : Option Bool => b.elim
          (fun J => ∀ hij : i < j, (Δ.pairData i j hij.ne).IsPath J) fun c =>
            cond c (S i j) (S' i j))
        (by
          rintro (_ | _ | _)
          exacts [hpath, hS' i j hij, hS i j hij])
    exact ⟨U, hU, hUd, fun J hJ =>
      ⟨hUP J hJ (some true), hUP J hJ (some false), hUP J hJ none⟩⟩
  · obtain ⟨F, hF, hK⟩ := hP J fun i j hij => (hJ i j hij).1
    obtain ⟨F', hF', hK'⟩ := hP' J fun i j hij => (hJ i j hij).2.1
    have hpath : ∀ i j (hij : i < j), (Δ.pairData i j hij.ne).IsPath (J i j) :=
      fun i j hij => (hJ i j hij).2.2 hij
    obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
    refine ⟨fun i j l K => F i j l K ∧ F' i j l K, fun i j l hij hjl T hT => ?_,
      fun K K' hKF hK'F => ⟨hK K K' (fun i j l a b => (hKF i j l a b).1)
        fun i j l a b => (hK'F i j l a b).1,
        hK' K K' (fun i j l a b => (hKF i j l a b).2) fun i j l a b => (hK'F i j l a b).2⟩⟩
    obtain ⟨hne, U, hU, hUd, hUP⟩ := holdsForGenericTriangleFamily_forall (hJ₀ i j).1 (hJ₀ j l).1
      (hpath i j hij) (hpath j l hjl) (hpath i l (hij.trans hjl))
      (P := fun b : Bool => cond b (F i j l) (F' i j l))
      (Bool.forall_bool.2 ⟨hF' i j l hij hjl, hF i j l hij hjl⟩) T hT
    exact ⟨hne, U, hU, hUd, fun K hK => ⟨hUP K hK true, hUP K hK false⟩⟩

namespace TwoHandle

variable (Φ : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
  (hc : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X Flavour.hat s) a,
    IsMoveComposite n n' a ↔ a = Φ X s n n')
  (hΦ : ∀ (X : BasedThreeManifold) (s : X.SpinClass), IsTransitiveSystem (Φ X s))

/-- For the paths `J` and families `L`, the maps `G` and `G'` are, read in the systems, the
triangle maps of the cycles `θ` and `θ'`. -/
def AreTopMaps {M : MultiDiagram 4} [Subsingleton (Fin M.k)] {Δ : MultiAnalyticData M}
    {m : Fin M.k} {X X₀ X₁ : BasedThreeManifold}
    (E₀ : PairEmbedding X₀ Δ m (show (0 : Fin 4) < 1 by decide))
    (E₁ : PairEmbedding X₁ Δ m (show (0 : Fin 4) < 2 by decide))
    (E : PairEmbedding X Δ m (show (0 : Fin 4) < 3 by decide))
    (θ : M.Generator 1 2) (θ' : M.Generator 2 3)
    (G : totalModule X₀ Flavour.hat →ₗ[(ZMod 2)[X]] totalModule X₁ Flavour.hat)
    (G' : totalModule X₁ Flavour.hat →ₗ[(ZMod 2)[X]] totalModule X Flavour.hat)
    (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
    (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) : Prop :=
  ∀ (j₀ : J 0 1 ∈ GenericPaths E₀.diagram) (j₁ : J 0 2 ∈ GenericPaths E₁.diagram)
    (j : J 0 3 ∈ GenericPaths E.diagram) (h : HS.TriangleFacts M ∅ J L)
    (hθ : pairDifferential M J (show (1 : Fin 4) < 2 by decide) (Finsupp.single θ 1) = 0)
    (hθ' : pairDifferential M J (show (2 : Fin 4) < 3 by decide) (Finsupp.single θ' 1) = 0),
    G = canonicalMap (hc X₀) (hc X₁) (twoHandleMap (hjl := show (1 : Fin 4) < 2 by decide) j₀ j₁
        (hΦ X₀) (hΦ X₁) (isTriangleChainMap_of_triangleFacts h _ _)
        ⟨Finsupp.single θ 1, LinearMap.mem_ker.2 hθ⟩) ∧
      G' = canonicalMap (hc X₁) (hc X) (twoHandleMap (hjl := show (2 : Fin 4) < 3 by decide) j₁ j
        (hΦ X₁) (hΦ X) (isTriangleChainMap_of_triangleFacts h _ _)
        ⟨Finsupp.single θ' 1, LinearMap.mem_ker.2 hθ'⟩)

variable {X X₀ X₁ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- For generic choices in every small model of the surgery triangle of the knot, whose pairs lie
in the three manifolds by one map of the surface into the exterior, `G` and `G'` are the maps of
the two tops. -/
def IsTopMapPair (D₀ : DualTube X X₀ T) (D₁ : DualTube X₀ X₁ D₀.tube)
    (G : totalModule X₀ Flavour.hat →ₗ[(ZMod 2)[X]] totalModule X₁ Flavour.hat)
    (G' : totalModule X₁ Flavour.hat →ₗ[(ZMod 2)[X]] totalModule X Flavour.hat) : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    [CompactSpace S] [ConnectedSpace S] (n : ℕ) (F : TriangleFrame S n)
    (hS : _root_.Surface.IsOfType S (n + 1) 0 0) (ι : S → X.carrier)
    (Q K' : Set S) (circ : S → Fin (n + 1)) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K' circ lo hi ch q hε hε')
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (Δ : MultiAnalyticData (F.quadruple hs hS hconn))
    (E₀ : PairEmbedding X₀ Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 1 by decide))
    (E₁ : PairEmbedding X₁ Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 2 by decide))
    (E : PairEmbedding X Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 3 by decide)),
    (F.quadruple hs hS hconn).IsAdmissible → (∀ x, ι x ∈ K.complement) →
    (∀ x, E.inclusion x = ι x) → (∀ x, D₀.toBase (E₀.inclusion x) = ι x) →
    (∀ x, D₀.toBase (D₁.toBase (E₁.inclusion x)) = ι x) →
      Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ =>
        AreTopMaps Φ hc hΦ E₀ E₁ E (hs.topFirst hS hconn) (hs.topSecond hS hconn) G G' J L

/-- **One corner.**  Maps which are those of the tops for generic choices are exact. -/
theorem exact_of_isTopMapPair
    (hgen : ∀ {M : MultiDiagram 4} [Subsingleton (Fin M.k)] (Δ : MultiAnalyticData M)
      {m : Fin M.k} {X : BasedThreeManifold} {i j : Fin 4} {h : i < j}
      (E : PairEmbedding X Δ m h),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
        (Δ.pairData i j h.ne).HoldsForGenericPath fun J => J ∈ O → J ∈ GenericPaths E.diagram)
    (hT : T.PreservesOrientation X.orientation) (hb : X.basepoint ∉ T.closedTube)
    (D₀ : DualTube X X₀ T) (D₁ : DualTube X₀ X₁ D₀.tube)
    {G : totalModule X₀ Flavour.hat →ₗ[(ZMod 2)[X]] totalModule X₁ Flavour.hat}
    {G' : totalModule X₁ Flavour.hat →ₗ[(ZMod 2)[X]] totalModule X Flavour.hat}
    (hG : IsTopMapPair Φ hc hΦ D₀ D₁ G G') : Exact G G' := by
  classical
  have hK {y : X.carrier} (hy : y ∉ T.closedTube) : y ∈ K.complement :=
    mem_complement_iff_notMem_range.2 fun ⟨a, ha⟩ =>
      hy (T.mem_closedTube_iff_one.2 ⟨(a, 0), by simp, (T.core 0 a).trans ha⟩)
  have hbK := hK hb
  obtain ⟨S, _, _, _, _, _, _, n, F, hS, hcoarse, ι, _, hιT, -, -, ε₂, hε₂, hemb⟩ :=
    exists_triangle_pairEmbeddings hT D₀.filling (DualTube.fillingTwice D₀ D₁)
      (Filling.meridian hT) (X₀ := X₀) (X₁ := X₁) (X₂ := X) ⟨X.basepoint, hbK⟩ hb
      (D₀.filling_extend_basepoint hbK) (DualTube.fillingTwice_extend_basepoint D₀ D₁ hbK)
      (Filling.extend_meridian hT hbK)
  have hι (x : S) : ι x ∈ K.complement := hK (hιT x)
  obtain ⟨Q, K', circ, lo, hi, ch, q, z, -, ε₁, hε₁, hmodel⟩ := F.exists_triangleModel hS hcoarse
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (lt_min hε₁ hε₂) one_pos)
  obtain ⟨hlt, hε'⟩ := lt_min_iff.1 hlt
  obtain ⟨hlt₁, hlt₂⟩ := lt_min_iff.1 hlt
  obtain ⟨hs, hmodel⟩ := hmodel ε hε hε'.le hlt₁
  obtain ⟨-, hconn, hE⟩ := hemb Q K' circ lo hi ch q ε hε hε'.le hs hlt₂
  obtain ⟨hadm, hmodel⟩ := hmodel hconn
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (F.quadruple hs hS hconn)
  obtain ⟨O, g, H⟩ := hmodel Δ
  obtain ⟨E₀, E₁, E, i₀, i₁, i₂, -⟩ := hE Δ hadm
  have hW := hG S n F hS ι Q K' circ lo hi ch q ε hε hε'.le hs hconn Δ E₀ E₁ E hadm hι
    (fun x => (congrFun i₂ x).trans (Filling.extend_meridian hT (hι x)))
    (fun x => by
      rw [show E₀.inclusion x = D₀.filling.extend (ι x) from congrFun i₀ x,
        D₀.filling_extend (hι x), Equiv.apply_symm_apply])
    (fun x => by
      rw [show E₁.inclusion x = (DualTube.fillingTwice D₀ D₁).extend (ι x) from congrFun i₁ x,
        DualTube.fillingTwice_extend D₀ D₁ (hι x), Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])
  obtain ⟨J, L, j₀, j₁, j, h, hθ, hθ', -, hJL, hexact⟩ :=
    exists_exact_twoHandleMap_of_model (E₀ := E₀) (E₁ := E₁) (E := E) (hc X) (hc X₀) (hc X₁)
      (hΦ X) (hΦ X₀) (hΦ X₁) H
      (fun i j hij => by
        obtain ⟨U, hUδ, hU, hP⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved _
          (hadm.pair hij.ne) (Δ.pairData i j hij.ne)
        exact ⟨U, hUδ, hU, fun J hJ => (hP J hJ).2.2.1⟩)
      (Δ.holdsForGenericTriangleFamilies_and
        (Δ.holdsForGenericPaths_triangleFacts hadm H.notMem H.vanishes)
        (Δ.holdsForGenericTriangleFamilies_and
          (Δ.holdsForGenericPaths_triangleFacts (z := ∅) hadm (by simp) (by simp)) hW))
      (MultiDiagram.exists_isLevelSystem _ H.notMem H.vanishes) (hgen Δ E₀) (hgen Δ E₁) (hgen Δ E)
      (fun _ _ _ _ => True) fun i j hij => HS.holdsForGenericPath_of_forall _ fun _ => trivial
  obtain ⟨e, e'⟩ := hJL j₀ j₁ j h hθ hθ'
  rw [e, e']
  exact hexact

/-- **The three corners.**  If the maps of the last two cobordisms read by the dual tubes of any
knot are those of the tops for generic choices, the maps of every surgery triangle are exact at
each corner. -/
theorem exact_triangle_of_isTopMapPair
    (hgen : ∀ {M : MultiDiagram 4} [Subsingleton (Fin M.k)] (Δ : MultiAnalyticData M)
      {m : Fin M.k} {X : BasedThreeManifold} {i j : Fin 4} {h : i < j}
      (E : PairEmbedding X Δ m h),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
        (Δ.pairData i j h.ne).HoldsForGenericPath fun J => J ∈ O → J ∈ GenericPaths E.diagram)
    (F : ∀ {Y Y' : BasedThreeManifold}, BasedCobordism Y Y' →
      (totalModule Y Flavour.hat →ₗ[(ZMod 2)[X]] totalModule Y' Flavour.hat))
    (hF : ∀ {Y Y₀ Y₁ : BasedThreeManifold} {L : Knot.Link (𝓡 3) Y.carrier 1} {S : Knot.Tube L}
      (hS : S.PreservesOrientation Y.orientation) (D₀ : DualTube Y Y₀ S)
      (D₁ : DualTube Y₀ Y₁ D₀.tube) (V₁ : BasedCobordism Y₀ Y₁) (V₂ : BasedCobordism Y₁ Y),
      D₁.IsReadBy V₁ → (DualTube.last hS D₀ D₁).IsReadBy V₂ →
        IsTopMapPair Φ hc hΦ D₀ D₁ (F V₁) (F V₂))
    {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ X}
    (h : IsSurgeryTriangle T W₀ W₁ W₂) :
    Exact (F W₀) (F W₁) ∧ Exact (F W₁) (F W₂) ∧ Exact (F W₂) (F W₀) :=
  exact_of_corner (M := fun Y => totalModule Y Flavour.hat) (fun W => ⇑(F W))
    (fun hS D₀ D₁ V₁ V₂ hb r₁ r₂ =>
      exact_of_isTopMapPair Φ hc hΦ hgen hS hb D₀ D₁ (hF hS D₀ D₁ V₁ V₂ r₁ r₂)) h

end TwoHandle

end FloerAnalysis

end

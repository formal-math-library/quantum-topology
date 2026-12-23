import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.CoCartesianEdges
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.SplitStars
import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.LanglandsSpectral.HK.Family.LastVertexExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionExtension

/-!
# The Segal condition for the bimodules between two algebras

A family of bimodules over an object `I` of `Δᵐ` is given by the families over the cells of `I`.

## Main results

* `Checks.MoritaMapping.isStablyExtendable_proj`
* `Checks.MoritaMapping.isDeltaMonoidal_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat SatakeTheory

noncomputable section

namespace Checks.MoritaMapping

variable {m n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- The star of the cells of an object. -/
def cellStar (I : Fin m → SimplexCategory) (c : Fin n ≃ DeltaN.Cell I) :
    Star.{u} n ⟶ NDelta.{u} m :=
  starOf fun i => (DeltaN.cellHom.{u} I (c i)).op

/-- A star with the objects over the interval as first coordinate. -/
def intervalStar (w : Star.{u} n ⟶ NDelta.{u} m) : Star.{u} n ⊗ interval.{u} ⟶ NDelta.{u} (m + 1) :=
  lift (snd _ _) (fst _ _ ≫ w) ≫ intervalBase.{u} m

/-- Marked maps extend stably from the leaves of the star of the cells, over every object over the
interval. -/
theorem isStablyExtendable_intervalStar (hp : IsDeltaMonoidal (m + 1) p)
    (I : Fin m → SimplexCategory) (c : Fin n ≃ DeltaN.Cell I) (z : interval.{u} _⦋0⦌) :
    IsStablyExtendable p (Star.points Star.leaf) Set.univ
      (lift (𝟙 _) (SSet.const z) ≫ intervalStar (cellStar I c)) := by
  let a : SimplexCategory := (((z : ComposableArrows _ 0).obj 0).unop.left).shape 0
  let w : Star.{u} n ⟶ NDelta.{u} (m + 1) := starOf fun i => (tailHom.{u} a I (c i)).op
  have h : IsStablyExtendable p (Star.points Star.leaf) Set.univ w :=
    isStablyExtendable_starOf hp.isCoCartesianFibration (splitsFibre_tailHom hp a I c)
  have ha : SSet.const (nerveEquiv.symm (op (DeltaN.of.{u} fun _ : Fin 1 => a))) =
      (SSet.const ((NDelta.overProj.{u} _).app _ z) : Star.{u} n ⟶ NDelta.{u} 1) :=
    congrArg SSet.const (ComposableArrows.ext₀ (congrArg op (ULift.ext _ _ (funext fun k =>
      congrArg (((z : ComposableArrows _ 0).obj 0).unop.left).shape (Subsingleton.elim 0 k)))))
  have h₁ : w ≫ NDelta.split.{u} m ≫ fst _ _ = SSet.const ((NDelta.overProj.{u} _).app _ z) :=
    ((starOf_comp _ (DeltaN.head m).op).trans (starOf_id n _)).trans ha
  have h₂ : w ≫ NDelta.split.{u} m ≫ snd _ _ = cellStar I c :=
    starOf_comp _ (DeltaN.tail m).op
  have H : w = lift (𝟙 _) (SSet.const z) ≫ intervalStar (cellStar I c) := by
    rw [← cancel_mono (NDelta.split.{u} m), intervalStar, intervalBase]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) (by simpa using h₂)
  exact H ▸ h

/-- The edges of the star of the cells are inert. -/
theorem isInertEdge_cellStar (I : Fin m → SimplexCategory) (c : Fin n ≃ DeltaN.Cell I)
    (e : (Star.{u} n) _⦋1⦌) : NDelta.IsInertEdge ((cellStar I c).app _ e) := by
  rcases Star.edge_cases e with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [σ_naturality_apply]
    exact isInertEdge_degenerate _ _
  · exact (congrArg NDelta.IsInertEdge (starOf_rayEdge
      (fun i => (DeltaN.cellHom.{u} I (c i)).op) i)).mpr (NDelta.isInertEdge_cellEdge I (c i))

/-- If a family over the star of the cells sends the star to coCartesian edges and consists of
bimodules at the leaves, it consists of bimodules at the centre. -/
theorem isCoCartesianEdge_cellStar_centre (hp : IsDeltaMonoidal (m + 1) p)
    (I : Fin m → SimplexCategory) (c : Fin n ≃ DeltaN.Cell I) (F : interval.{u} ⊗ Star.{u} n ⟶ C)
    (hF : F ≫ p = interval.{u} ◁ cellStar I c ≫ intervalBase.{u} m)
    (hFM : ∀ z s, IsCoCartesianEdge p (F.app _ (interval.{u}.σ 0 z, s))) (e : interval.{u} _⦋1⦌)
    (hleaf : ∀ i, IsCoCartesianEdge p (F.app _ (e, (Star.{u} n).σ 0 (Star.leaf i)))) :
    IsCoCartesianEdge p (F.app _ (e, (Star.{u} n).σ 0 (Star.centre n))) := by
  let ε : Δ[1] ⟶ interval.{u} := SSet.yonedaEquiv.symm e
  let F' : Star.{u} n ⊗ Δ[1] ⟶ C := lift (snd _ _ ≫ ε) (fst _ _) ≫ F
  have hFe : ∀ s, F'.app _ (s, stdSimplex.objEquiv.symm (𝟙 _)) = F.app _ (e, s) := fun s =>
    congrArg (fun x => F.app _ (x, s)) (yonedaEquiv_symm_app_id e)
  rw [← hFe]
  refine LanglandsSpectral.isCoCartesianEdge_centre hp.isCoCartesianFibration
    (_ ◁ ε ≫ intervalStar (cellStar I c)) ?_ F' ?_ (fun i x => ?_) fun i => (hFe _).symm ▸ hleaf i
  · rw [lift_whiskerLeft_assoc, const_comp]
    exact isStablyExtendable_intervalStar hp I c _
  · rw [Category.assoc, hF]
    rfl
  · exact (congrArg (fun y => IsCoCartesianEdge p (F.app _ (y, (Star.rayEdge i).edge)))
      (σ_naturality_apply ε 0 x)).mpr (hFM _ _)

/-- Marked maps to the bimodules extend stably from the leaves of the star of the cells. -/
theorem isStablyExtendable_proj (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (I : Fin m → SimplexCategory) (c : Fin n ≃ DeltaN.Cell I) :
    IsStablyExtendable (deltaBimodules.proj p A B) (Star.points Star.leaf) Set.univ
      (cellStar I c) := by
  intro T T' f hf hfM
  have hpc := hp.isCoCartesianFibration
  let K := Star.points (Star.leaf.{u} (n := n))
  let w := cellStar.{u} I c
  obtain ⟨G, hG, hGR, hGv, hext⟩ :=
    exists_extension_of_family hA.1 hB.1 (K.unionProd T') f (fst _ _ ≫ w) hf
  let φ : interval.{u} ⊗ (Star.{u} n ⊗ T) ⟶ Star.{u} n ⊗ (interval.{u} ⊗ T) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  let ψ : Star.{u} n ⊗ (interval.{u} ⊗ T) ⟶ interval.{u} ⊗ (Star.{u} n ⊗ T) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hmem : familyBoundary.{u} (K.unionProd T') =
      (K.unionProd (familyBoundary.{u} T')).preimage φ := by
    rw [familyBoundary_eq_unionProd, familyBoundary_eq_unionProd]
    ext d ⟨ε, s, t⟩
    refine (Subcomplex.mem_unionProd_iff _ (K.unionProd T') (ε, s, t)).trans ?_
    refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff K _ (φ.app d (ε, s, t))).symm
    refine (or_congr (Subcomplex.mem_unionProd_iff K T' (s, t)) Iff.rfl).trans (Iff.trans ?_
      (or_congr (Subcomplex.mem_unionProd_iff _ T' (ε, t)) Iff.rfl).symm)
    exact or_right_comm
  have hM := (FieldTheoryResults.DefectTriple.hasMarkedExtensions_of_forall_vertex hpc
    (isStablyExtendable_intervalStar hp I c) (familyBoundary.{u} T')
      (fst interval.{u} T)).of_inverse φ ψ (by ext <;> rfl) (by ext <;> rfl) hmem
        (fun _ => Iff.rfl) (v := interval.{u} ◁ (fst _ _ ≫ w) ≫ intervalBase.{u} m) rfl
  obtain ⟨F, hF, hFp, hFM⟩ := hM G hG (by
    rintro ⟨⟨ε, s, t⟩, h⟩ (⟨-, ⟨z, y⟩, hzy⟩ | h')
    · obtain ⟨hε, rfl⟩ := Prod.mk.inj hzy
      rcases h with hs | hE
      · obtain rfl := hε
        refine (congrArg (IsCoCartesianEdge p) ((hGR _ (interval.{u}.σ 0 z, s, T.σ 0 y) hs).trans
          (edgeValue_app f ⟨(s, T.σ 0 y), hs⟩ z).symm)).mpr ?_
        refine (isCoCartesianEdge_proj_iff hpc hA hB _ ?_).1
          (hfM ⟨(s, T.σ 0 y), hs⟩ (Or.inl ⟨Set.mem_univ _, y, rfl⟩)) z
        exact (congrArg NDelta.IsInertEdge (ConcreteCategory.congr_hom (NatTrans.congr_app hf _)
          ⟨(s, T.σ 0 y), hs⟩)).mpr (isInertEdge_cellStar I c s)
      · have hE' := hE
        simp only [Subfunctor.iSup_obj] at hE'
        obtain ⟨v, ⟨x, s', t'⟩, hx⟩ := Set.mem_iUnion.1 hE'
        have hx' : ((NDelta.endpoint.{u} v).app _ x, (s', t')) = (ε, (s, T.σ 0 y)) := hx
        obtain ⟨rfl, hst⟩ := Prod.mk.inj hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
        refine (congrArg (IsCoCartesianEdge p) (hGv v _ (x, s', T.σ 0 y) (Or.inr hE))).mpr
          (isCoCartesianEdge_ends hA hB v ?_ (isInertEdge_cellStar I c s'))
        have h := isInertEdge_degenerate _ ((NDelta.overProj.{u} _).app _ z)
        rw [← σ_naturality_apply] at h
        exact (congrArg (fun e => NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e)) hε).mpr h
    · exact absurd h'.1 (Set.notMem_empty _))
  have hleaf : ∀ i (t : T _⦋0⦌), (Star.leaf i, t) ∈ (K.unionProd T').obj (op ⦋0⦌) := fun i t =>
    (Subcomplex.mem_unionProd_iff K T' (Star.leaf i, t)).2 (Or.inr
      (le_iSup (fun j => Subcomplex.ofSimplex (Star.leaf.{u} (n := n) j)) i _
        (Subcomplex.mem_ofSimplex_obj _)))
  obtain ⟨f', hf', hfR, hfτ⟩ := hext F hF hFp (by
    rintro e ⟨s, t⟩ ht he
    -- outside the given part the vertex of the star is the centre
    obtain rfl : s = Star.centre n := by
      rcases h : Star.vertexAt s 0 with _ | ⟨⟨i⟩⟩
      · exact Star.simplex_ext (Fin.forall_fin_one.2 h)
      · obtain rfl : s = Star.leaf i := Star.simplex_ext (Fin.forall_fin_one.2 h)
        exact absurd (hleaf i t) ht
    let j : Star.{u} n ⟶ Star.{u} n ⊗ T := lift (𝟙 _) (SSet.const t)
    have hj : ∀ s : (Star.{u} n) _⦋1⦌, j.app _ s = (s, T.σ 0 t) := fun s =>
      Prod.ext rfl (const_app_one t s)
    have hjF : ∀ e s, (interval.{u} ◁ j ≫ F).app _ (e, s) = F.app _ (e, s, T.σ 0 t) := fun e s =>
      congrArg (fun x => F.app _ (e, x)) (hj s)
    refine (congrArg (IsCoCartesianEdge p) (hjF e _)).mp (isCoCartesianEdge_cellStar_centre hp I c
      (interval.{u} ◁ j ≫ F) ?_ (fun z s => ?_) e fun i => ?_)
    · rw [Category.assoc, hFp, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst_assoc,
        Category.id_comp]
    · rw [hjF]
      exact hFM _ (Or.inl ⟨Set.mem_univ _, (z, t), rfl⟩)
    · have h : F.app _ (e, (Star.{u} n ⊗ T).σ 0 (Star.leaf i, t)) =
          (family f).app _ (e, (K.unionProd T' : SSet.{u}).σ 0 ⟨(Star.leaf i, t), hleaf i t⟩) := by
        refine Eq.trans ?_ (hGR _ (e, (Star.{u} n ⊗ T).σ 0 (Star.leaf i, t))
          ((K.unionProd T' : SSet.{u}).σ 0 ⟨(Star.leaf i, t), hleaf i t⟩).2)
        rw [← hF]
        rfl
      exact (congrArg (IsCoCartesianEdge p) ((hjF e _).trans h)).mpr
        (isCoCartesianEdge_family f he _))
  refine ⟨f', hfR, hfτ, ?_⟩
  rintro ⟨s, t⟩ (⟨-, y, hy⟩ | h')
  · obtain rfl : t = T.σ 0 y := hy
    refine isCoCartesianEdge_proj_of_values hpc hA.1 hB.1 _ fun ζ => ?_
    refine (congrArg (IsCoCartesianEdge p) (edgeValue_app f' _ ζ)).mpr ?_
    rw [hf']
    exact hFM _ (Or.inl ⟨Set.mem_univ _, (ζ, y), rfl⟩)
  · exact absurd h'.1 (Set.notMem_empty _)

/-- **The bimodules between two algebras satisfy the Segal condition**: a bimodule over an object of
`Δᵐ` is given by those over its cells. -/
theorem isDeltaMonoidal_proj (hp : IsDeltaMonoidal (m + 1) p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (h : IsCoCartesianFibration (deltaBimodules.proj p A B)) :
    IsDeltaMonoidal m (deltaBimodules.proj p A B) where
  isCoCartesianFibration := h
  segal I :=
    let c := (DeltaN.cellEquiv I).symm
    splitsFibre_of_equiv (O := (DeltaN.{u} m)ᵒᵖ) c
      (splitsFibre_of_isStablyExtendable h _ (isStablyExtendable_proj hp hA hB I c))

end Checks.MoritaMapping

end

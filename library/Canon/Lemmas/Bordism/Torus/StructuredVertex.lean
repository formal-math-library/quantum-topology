import Canon.Lemmas.Bordism.Torus.StrSimplexCut
import Canon.Lemmas.Bordism.Torus.StructuredTransport

/-!
# Every vertex is joined to the cell of a structured manifold

A vertex of a level of the bordisms with structure is the graph of a bordism in some
`ℝ^r × ℝ^2`.  Its manifold, with its structure and its two box coordinates, is a structured
manifold whose cell lies in the path component of the vertex: the extra coordinate of the
one-point simplex and the linear coordinates are reached by a path of placements.

## Main definitions

* `HigherBord.StrSimplex.toStructuredSubset`: the structured manifold under a vertex.
* `HigherBord.boxCoord r`: the box coordinates.

## Main results

* `HigherBord.StrSimplex.fits_boxCoord`: it fits the shrunk intervals of the vertex.
* `HigherBord.exists_cls_eq_cell`: the statement.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n r a b : ℕ}

/-- The box coordinates, as a linear map on the ambient space of a vertex. -/
def boxCoord (r : ℕ) : Ambient r (1 + 1) 0 →L[ℝ] (Fin (1 + 1) → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The point of the total space over the one-point simplex with the same `ℝ^r` and box
coordinates. -/
def Total.ofAmbient (v : Ambient r (1 + 1) 0) : Total r (1 + 1) 0 :=
  (v.1, v.2.1, ExtSimplex.vertex 0)

theorem Total.ofAmbient_toAmbient (x : Total r (1 + 1) 0) : Total.ofAmbient x.toAmbient = x :=
  Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

theorem Total.ofAmbient_mem {M : Set (Total r (1 + 1) 0)} {v : Ambient r (1 + 1) 0}
    (hv : v ∈ Total.toAmbient '' M) :
    Total.ofAmbient v ∈ M ∧ (Total.ofAmbient v).toAmbient = v := by
  obtain ⟨x, hx, rfl⟩ := hv
  rw [Total.ofAmbient_toAmbient]
  exact ⟨hx, rfl⟩

variable {k : Fin (1 + 1) → ℕ} (σ : StrSimplex F E r n (1 + 1) k 0)

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
theorem PBordSimplex.tangentSpace_snd_snd_eq_zero {σ : PBordSimplex r n (1 + 1) k 0}
    {v u : Ambient r (1 + 1) 0} (hv : v ∈ Total.toAmbient '' σ.M)
    (hu : u ∈ tangentSpace (Total.toAmbient '' σ.M) v) : u.2.2 = 0 := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨hxM, c, G, -, hG, hmaps, -⟩ := σ.submersion x hx
  rw [tangentSpace_eq_ker hG hxM] at hu
  have h := hmaps u (by simpa using hu)
  change u.2.2 ∈ simplexDirection 0 at h
  rw [mem_simplexDirection] at h
  funext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  simpa using h

/-- The vertical tangent space of a vertex and the tangent space in the ambient space agree. -/
noncomputable def StrSimplex.tangentEquiv (v : Total.toAmbient '' σ.M) :
    tangentSpace (Total.toAmbient '' σ.M) (v : Ambient r (1 + 1) 0) ≃ₗ[ℝ]
      verticalSpace σ.M (Total.ofAmbient (v : Ambient r (1 + 1) 0)) where
  toFun u := ⟨(u.1.1, u.1.2.1), by
    change ((u.1.1, u.1.2.1, 0) : Ambient r (1 + 1) 0) ∈
      tangentSpace (Total.toAmbient '' σ.M) (Total.ofAmbient (v : Ambient r (1 + 1) 0)).toAmbient
    rw [(Total.ofAmbient_mem v.2).2,
      show ((u.1.1, u.1.2.1, 0) : Ambient r (1 + 1) 0) = u.1 from Prod.ext rfl (Prod.ext rfl
        (σ.toPBordSimplex.tangentSpace_snd_snd_eq_zero v.2 u.2).symm)]
    exact u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(w.1.1, w.1.2, 0), by
    have h : ((w.1.1, w.1.2, 0) : Ambient r (1 + 1) 0) ∈
        tangentSpace (Total.toAmbient '' σ.M)
          (Total.ofAmbient (v : Ambient r (1 + 1) 0)).toAmbient :=
      w.2
    rwa [(Total.ofAmbient_mem v.2).2] at h⟩
  left_inv u := Subtype.ext (Prod.ext rfl (Prod.ext rfl
    (σ.toPBordSimplex.tangentSpace_snd_snd_eq_zero v.2 u.2).symm))
  right_inv _ := rfl

/-- The manifold of a vertex with its structure, in the ambient vector space. -/
noncomputable def StrSimplex.toStructuredSubset :
    StructuredSubset F E n (Ambient r (1 + 1) 0) where
  carrier := Total.toAmbient '' σ.M
  isSubmanifold := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨-, c, G, hc, hG, -⟩ := σ.submersion x hx
    exact ⟨c, G, hc, hG⟩
  base v := σ.base ⟨Total.ofAmbient (v : Ambient r (1 + 1) 0), (Total.ofAmbient_mem v.2).1⟩
  continuous_base := σ.continuous_base.comp ((((continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      continuous_const)).subtype_mk _)
  triv v := (σ.tangentEquiv v).trans
    (σ.triv ⟨Total.ofAmbient (v : Ambient r (1 + 1) 0), (Total.ofAmbient_mem v.2).1⟩)
  continuous_triv := by
    let ψ : {w : Ambient r (1 + 1) 0 × Ambient r (1 + 1) 0 // w.1 ∈ Total.toAmbient '' σ.M ∧
        w.2 ∈ tangentSpace (Total.toAmbient '' σ.M) w.1} → verticalBundle σ.M := fun q =>
      ⟨(Total.ofAmbient q.1.1, (q.1.2.1, q.1.2.2.1)), (Total.ofAmbient_mem q.2.1).1,
        (σ.tangentEquiv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).2⟩
    have h1 : Continuous fun q : {w : Ambient r (1 + 1) 0 × Ambient r (1 + 1) 0 //
        w.1 ∈ Total.toAmbient '' σ.M ∧ w.2 ∈ tangentSpace (Total.toAmbient '' σ.M) w.1} => q.1 :=
      continuous_subtype_val
    have hψ : Continuous ψ :=
      (((h1.fst.fst).prodMk (h1.fst.snd.fst.prodMk continuous_const)).prodMk
        (h1.snd.fst.prodMk h1.snd.snd.fst)).subtype_mk _
    exact σ.continuous_triv.comp hψ

/-- The manifold of a vertex fits the shrunk intervals of the vertex. -/
theorem StrSimplex.fits_boxCoord (σ : StrSimplex F E r n (1 + 1) (fun i => (index a b i).len) 0)
    (I : Cuts a b) (hI : σ.I = I) : σ.toStructuredSubset.Fits (boxCoord r) I.shrink := by
  subst hI
  let K : Set ((Fin (1 + 1) → ℝ) × ExtSimplex 0) :=
    (Set.univ.pi fun i => Icc ((Cuts.shrink σ.I).left i 0) ((Cuts.shrink σ.I).right i (Fin.last _)))
      ×ˢ Set.univ
  have : CompactSpace (ExtSimplex 0) := by
    have : Finite (ExtSimplex 0) := Finite.of_subsingleton
    exact Finite.compactSpace
  have hK : IsCompact K := (isCompact_univ_pi fun i => isCompact_Icc).prod isCompact_univ
  have hKI : K ⊆ boxFamily σ.I := by
    rintro ⟨y, s⟩ ⟨hy, -⟩ i
    obtain ⟨h1, h2⟩ := hy i trivial
    have h0 := (σ.I i).lt 0 (ExtSimplex.vertex 0)
    have hl := (σ.I i).lt (Fin.last _) (ExtSimplex.vertex 0)
    rw [ExtSimplex.eq_vertex_zero s]
    constructor
    · exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)) h1
    · exact lt_of_le_of_lt h2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  refine ⟨⟨Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' K), image_mono inter_subset_left,
    (σ.proper K hKI hK).image Total.continuous_toAmbient, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hbox
    exact ⟨x, ⟨hx, fun i _ => ⟨(hbox i).1.le, (hbox i).2.le⟩, trivial⟩, rfl⟩
  · intro i j v hv hbox ha hb w
    obtain ⟨x, hx, rfl⟩ := hv
    have ha' : (σ.I i).a j x.2.2 ≤ x.2.1 i := by
      rw [ExtSimplex.eq_vertex_zero x.2.2]
      exact (le_max_left _ _).trans ha
    have hb' : x.2.1 i ≤ (σ.I i).b j x.2.2 := by
      rw [ExtSimplex.eq_vertex_zero x.2.2]
      exact hb.trans (min_le_left _ _)
    obtain ⟨hxM, c, G, -, hG, -, hsurj⟩ := σ.cut_submersive i j x hx ha' hb'
    obtain ⟨u, hu, hpu⟩ := hsurj ((fun i' => w i'.1), 0) ⟨trivial, zero_mem _⟩
    refine ⟨u, ?_, fun i' hi' => ?_⟩
    · change u ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient
      rw [tangentSpace_eq_ker hG hxM]
      simpa using hu
    · rw [(boxCoord r).fderiv]
      exact congrFun (congrArg Prod.fst hpu) ⟨i', hi'⟩

/-- **Every vertex of a level is joined to the cell of a structured manifold**: the manifold
under it, with its box coordinates and its intervals moved inwards. -/
theorem exists_cls_eq_cell (p : Cell (PBordStrGamma F E n (1 + 1)) 1 a b) :
    ∃ (r : ℕ) (N : StructuredSubset F E n (Ambient r (1 + 1) 0)) (I : Cuts a b)
      (h : N.Fits (boxCoord r) I),
      SSet.π₀.mk p = SSet.π₀.mk (N.cell (boxCoord r) (boxCoord r).contDiff I h) := by
  obtain ⟨r, σ, I, hI, p', hp, hp'I, hp'G⟩ := exists_piZero_mk_eq_cutTo p
  let N := σ.toStructuredSubset
  have hN : N.Fits (boxCoord r) I.shrink := σ.fits_boxCoord I hI
  refine ⟨r, N, I.shrink, hN, hp.trans ?_⟩
  let V := Ambient r (1 + 1) 0
  let R := Module.finrank ℝ V
  let o := r + 1 + R
  let m := o + R
  let cV : V →L[ℝ] Fin R → ℝ := (StructuredSubset.coords V : V →L[ℝ] Fin R → ℝ)
  let P : V →L[ℝ] Fin m → ℝ := (padCLM R m).comp cV
  let Q : V →L[ℝ] Fin m → ℝ := (placeCLM R m o).comp cV
  let A₁ : V →L[ℝ] Fin m → ℝ := (padCLM r m).comp (ContinuousLinearMap.fst ℝ _ _)
  let A₂ : V →L[ℝ] Fin m → ℝ := (placeCLM 1 m r).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let q : Fin m → ℝ := placeCLM 1 m r fun _ => 1
  have hA : ∀ x : V, (A₁ + A₂) x = 0 → x.1 = 0 ∧ x.2.2 = 0 := fun x hx => by
    simpa using smul_padCLM_add_smul_placeCLM_eq_zero (a := (1 : ℝ)) (b := (1 : ℝ))
      (le_refl r) (by omega : r + 1 ≤ m) (x := x.1) (y := x.2.2)
      (show (1 : ℝ) • padCLM r m x.1 + (1 : ℝ) • placeCLM 1 m r x.2.2 = 0 by
        rw [one_smul, one_smul]
        exact hx)
  have hblock : ∀ (c d : ℝ) (x y : V), c • (A₁ + A₂) x + d • Q y = 0 →
      c • (A₁ + A₂) x = 0 ∧ d • y = 0 := by
    intro c d x y hxy
    have hq : d • y = 0 := by
      refine (StructuredSubset.coords V).injective (funext fun i => ?_)
      have := congrFun hxy ⟨o + i, by omega⟩
      rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      simpa [A₁, A₂, Q, cV, padCLM, placeCLM, (show (i : ℕ) < R from i.2),
        show ¬ o + (i : ℕ) < r by omega, show o + (i : ℕ) - r ≠ 0 by omega] using this
    have : d • Q y = 0 := by rw [← map_smul, hq, map_zero]
    rw [this, add_zero] at hxy
    exact ⟨hxy, hq⟩
  -- from the vertex to the coordinates far to the right
  have heA : ∀ (p : ℝ) (v : V), HasFDerivAt
      (fun w => ((1 - p) • ((A₁ + A₂) w - q) + p • Q w, boxCoord r w))
      (((1 - p) • (A₁ + A₂) + p • Q).prod (boxCoord r)) v := fun p v =>
    ((((A₁ + A₂).hasFDerivAt.sub_const q).const_smul (1 - p)).add
      (Q.hasFDerivAt.const_smul p)).prodMk (boxCoord r).hasFDerivAt
  have hinj : ∀ (p : ℝ) (x : V),
      (1 - p) • (A₁ + A₂) x + p • Q x = 0 → boxCoord r x = 0 → x = 0 := by
    intro p x hx hx'
    obtain ⟨h1, h2⟩ := hblock _ _ _ _ hx
    by_cases hp0 : p = 0
    · subst hp0
      obtain ⟨h3, h4⟩ := hA x (by simpa using h1)
      exact Prod.ext h3 (Prod.ext hx' h4)
    · exact (smul_eq_zero.1 h2).resolve_left hp0
  let A : Model F E n m (1 + 1) V :=
    { M := N.carrier
      isSubmanifold := N.isSubmanifold
      map := fun z => ((1 - z.2) • ((A₁ + A₂) z.1 - q) + z.2 • Q z.1, boxCoord r z.1)
      contDiff := (((contDiff_const.sub contDiff_snd).smul
          (((A₁ + A₂).contDiff.comp contDiff_fst).sub contDiff_const)).add
          (contDiff_snd.smul (Q.contDiff.comp contDiff_fst))).prodMk
        ((boxCoord r).contDiff.comp contDiff_fst)
      immersive := fun v _ p _ => by
        rw [(heA p v).fderiv, injective_iff_map_eq_zero]
        intro x hx
        exact hinj p x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
      injOn := fun p _ x _ y _ hxy => by
        refine sub_eq_zero.1 (hinj p (x - y) ?_ ?_)
        · have h1 : (1 - p) • ((A₁ + A₂) x - q) + p • Q x =
              (1 - p) • ((A₁ + A₂) y - q) + p • Q y := congrArg Prod.fst hxy
          rw [map_sub, map_sub]
          linear_combination (norm := module) h1
        · rw [map_sub, sub_eq_zero]
          exact congrArg Prod.snd hxy
      base := fun z => N.base z.1
      continuous_base := N.continuous_base.comp continuous_fst
      triv := fun z => N.triv z.1
      continuous_triv := N.continuous_triv.comp continuous_fst }
  have hfA : ∀ (v : V) (p : ℝ) (u : V), (fderiv ℝ (fun w => A.map (w, p)) v u) =
      ((1 - p) • (A₁ + A₂) u + p • Q u, boxCoord r u) := fun v p u => by
    change (fderiv ℝ (fun w => ((1 - p) • ((A₁ + A₂) w - q) + p • Q w, boxCoord r w)) v u) = _
    rw [(heA p v).fderiv]
    rfl
  have hAfit : ∀ p : Icc (0 : ℝ) 1, A.Fits I.shrink fun _ => p.1 := by
    intro p
    obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := hN
    refine ⟨⟨C, hCM, hC, fun v hv s hs => hbox v hv ((I.shrink.mem_boxFamily_iff _ s).1 hs)⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht i j v hv ((I.shrink.mem_boxFamily_iff _ s).1 hs)
      (by simpa [Cuts.left, ExtSimplex.eq_vertex_zero s] using! ha)
      (by simpa [Cuts.right, ExtSimplex.eq_vertex_zero s] using! hb) w
    refine ⟨u, hu, fun i' hi' => ?_⟩
    rw [hfA]
    have := hui i' hi'
    rwa [(boxCoord r).fderiv] at this
  -- back to the linear coordinates
  have hC : ∀ (p : ℝ) (x : V), (1 - p) • P x + p • Q x = 0 → x = 0 := fun p x hx => by
    obtain ⟨h1, h2⟩ := smul_padCLM_add_smul_placeCLM_eq_zero (by omega : R ≤ o) (le_refl m) hx
    have : (1 - p) • x + p • x = 0 := (StructuredSubset.coords V).injective (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0))
    simpa [← add_smul] using this
  let C := N.toFamily.modelWith (fun z : V × ℝ => (1 - z.2) • P z.1 + z.2 • Q z.1)
    (((contDiff_const.sub contDiff_snd).smul (P.contDiff.comp contDiff_fst)).add
      (contDiff_snd.smul (Q.contDiff.comp contDiff_fst)))
    (fun p _ x _ y _ hxy => sub_eq_zero.1 (hC p _ (by
      rw [map_sub, map_sub, smul_sub, smul_sub]
      linear_combination (norm := module) hxy)))
    (fun v _ p _ => by
      have h : HasFDerivAt (fun w => (1 - p) • P w + p • Q w) ((1 - p) • P + p • Q) v :=
        (P.hasFDerivAt.const_smul (1 - p)).add (Q.hasFDerivAt.const_smul p)
      change Injective (fderiv ℝ (fun w => (1 - p) • P w + p • Q w) v)
      rw [h.fderiv, injective_iff_map_eq_zero]
      exact fun x hx => hC p x (by simpa using hx))
    (fun z => boxCoord r z.1) ((boxCoord r).contDiff.comp contDiff_fst)
  have hCfit : ∀ p : Icc (0 : ℝ) 1, C.Fits I.shrink fun _ => p.1 := fun p =>
    N.toFamily.fits_modelWith (p := p) hN
  have eA : SSet.π₀.mk (A.cell I.shrink 0 (hAfit 0)) =
      SSet.π₀.mk (A.cell I.shrink 1 (hAfit 1)) := by
    refine A.piZero_mk_cell_zero_eq ?_ _ _
    obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := hN.toHomotopy
    refine ⟨⟨C, hCM, hC, fun v hv s hs =>
        hbox ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ v hv hs⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ i j v hv hs ha hb w
    refine ⟨u, hu, fun i' hi' => ?_⟩
    rw [hfA]
    have := hui i' hi'
    rwa [(boxCoord r).fderiv] at this
  have eC : SSet.π₀.mk (C.cell I.shrink 0 (hCfit 0)) = SSet.π₀.mk (C.cell I.shrink 1 (hCfit 1)) :=
    C.piZero_mk_cell_zero_eq (N.toFamily.fits_modelWith_edgeParam hN.toHomotopy) _ _
  have eC₀ : C.cell I.shrink 0 (hCfit 0) = N.cell (boxCoord r) (boxCoord r).contDiff I.shrink hN :=
    N.toFamily.cell_modelWith_eq (p := 0) (Nat.le_add_left R o) (fun w => by simp [P, cV]; rfl)
      (hCfit 0) hN
  have eAC : A.cell I.shrink 1 (hAfit 1) = C.cell I.shrink 1 (hCfit 1) := by
    refine Model.single_eq_of_graph_eq _ _ rfl ?_
    have hm : ∀ v : V, A.map (v, (1 : Icc (0 : ℝ) 1).1) = C.map (v, (1 : Icc (0 : ℝ) 1).1) :=
      fun v => by simp [A, C, StructuredFamily.modelWith]
    have hd : ∀ (v u : V), fderiv ℝ (fun w => A.map (w, (1 : Icc (0 : ℝ) 1).1)) v u =
        fderiv ℝ (fun w => C.map (w, (1 : Icc (0 : ℝ) 1).1)) v u := fun v u => by
      rw [funext hm]
    ext z
    constructor <;> rintro ⟨v, s, u, hbox, rfl⟩
    · exact ⟨v, s, u, hbox, by rw [hm, hd]; rfl⟩
    · exact ⟨v, s, u, hbox, by rw [hm, hd]; rfl⟩
  have hext : ∀ (x : Fin r → ℝ), extendZero m (padCLM r m x) = extendZero r x :=
    extendZero_padCLM (by omega)
  have eA₀ : A.cell I.shrink 0 (hAfit 0) = p' := by
    refine Subtype.ext (Prod.ext hp'I.symm (funext fun β => ?_))
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    rw [hp'G]
    have hmap : ∀ x : Total r (1 + 1) 0, A.map (x.toAmbient, 0) = (padCLM r m x.1, x.2.1) := by
      intro x
      refine Prod.ext ?_ rfl
      have hsum : x.2.2.1 = fun _ => 1 := funext fun i => by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simpa [Fin.sum_univ_succ] using x.2.2.2
      simp only [A, sub_zero, one_smul, zero_smul, add_zero, A₁, A₂, q]
      change padCLM r m x.1 + placeCLM 1 m r x.2.2.1 - placeCLM 1 m r (fun _ => 1) = padCLM r m x.1
      rw [hsum, add_sub_cancel_right]
    have hder : ∀ (v : N.carrier) (u : tangentSpace N.carrier (v : V)),
        fderiv ℝ (fun w => A.map (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u =
          (padCLM r m (u : V).1, (u : V).2.1) := by
      intro v u
      rw [hfA]
      refine Prod.ext ?_ rfl
      have h0 := σ.toPBordSimplex.tangentSpace_snd_snd_eq_zero v.2 u.2
      simp only [A₁, A₂, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      change padCLM r m (u : V).1 + placeCLM 1 m r (u : V).2.2 = _
      rw [h0, map_zero, add_zero]
    ext z
    constructor
    · rintro ⟨v, s, u, hbox, rfl⟩
      obtain ⟨x, hx, hxv⟩ := v.2
      obtain rfl : x = Total.ofAmbient (v : V) := by rw [← hxv, Total.ofAmbient_toAmbient]
      obtain rfl : s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero s
      have hm := hmap (Total.ofAmbient (v : V))
      rw [hxv] at hm
      refine ⟨⟨⟨(Total.ofAmbient (v : V), ((u : V).1, (u : V).2.1)), hx,
        (σ.tangentEquiv v u).2⟩, Prod.ext (Prod.ext ?_ ?_) rfl⟩, hbox⟩
      · change Total.toInf _ = (extendZero m (A.map ((v : V), (0 : ℝ))).1,
          (A.map ((v : V), (0 : ℝ))).2, ExtSimplex.vertex 0)
        rw [hm]
        exact Prod.ext (hext _).symm rfl
      · change (extendZero r (u : V).1, (u : V).2.1) = (extendZero m
          (fderiv ℝ (fun w => A.map (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).1,
          (fderiv ℝ (fun w => A.map (w, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).2)
        rw [hder v u]
        exact Prod.ext (hext _).symm rfl
    · rintro ⟨⟨⟨⟨x, w⟩, hx, hw⟩, rfl⟩, hbox⟩
      obtain ⟨x1, x2, s⟩ := x
      obtain rfl : s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero s
      let v : N.carrier :=
        ⟨Total.toAmbient (x1, x2, ExtSimplex.vertex 0), (x1, x2, ExtSimplex.vertex 0), hx, rfl⟩
      let u : tangentSpace N.carrier (v : V) := (σ.tangentEquiv v).symm ⟨w, hw⟩
      refine ⟨v, ExtSimplex.vertex 0, u, hbox, Prod.ext (Prod.ext ?_ ?_) rfl⟩
      · change Total.toInf _ = (extendZero m (A.map ((v : V), (0 : Icc (0 : ℝ) 1).1)).1,
          (A.map ((v : V), (0 : Icc (0 : ℝ) 1).1)).2, ExtSimplex.vertex 0)
        rw [show A.map ((v : V), (0 : Icc (0 : ℝ) 1).1) = _ from hmap _]
        exact Prod.ext (hext _).symm rfl
      · change (extendZero r w.1, w.2) = (extendZero m
          (fderiv ℝ (fun z => A.map (z, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).1,
          (fderiv ℝ (fun z => A.map (z, (0 : Icc (0 : ℝ) 1).1)) (v : V) u).2)
        rw [hder v u]
        exact Prod.ext (hext _).symm rfl
  rw [← eA₀, eA, eAC, ← eC, eC₀]

end HigherBord

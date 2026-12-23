/-
A collar and a split marked cube against one marked cube.
-/
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CollarBesideMarked
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCubeHoms
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.UnionIsos

/-!
# A collar beside a split marked cube

Composition with a map of the union of the collar and a split marked cube into one marked cube
is a weak equivalence out of unions of split cubes as soon as its collar component is a homotopy
equivalence on plain split cubes: the plain cubes lie in the collar and the marked ones in the
split cube, the two choices are independent up to homotopy in the marked cube, and on the split
cube there is no condition, the self-embeddings of a marked cube forming a contractible space.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.collarAndCube h`: the union.
* `FieldTheoryResults.DefectTriple.isBinaryDisjointUnion_collarAndCube`: it is the disjoint union.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_comp_collar`: the hypothesis on the collar from
  plain cubes.
* `FieldTheoryResults.DefectTriple.isWeakEquivalence_comp_of_inclCollar`: the weak equivalence.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} (h : d < n)

/-- The collar and a split marked cube. -/
abbrev collarAndCube : DefectUnion d n :=
  ⟨2, ![DefectPiece.collarPiece h, DefectPiece.cube d n true true]⟩

/-- The inclusion of the collar. -/
def inclCollar : onePiece (DefectPiece.collarPiece h) ⟶ collarAndCube h :=
  FormalUnion.incl (σ := fun _ : Fin 1 => 0) (b := collarAndCube h)
    fun _ _ _ => Subsingleton.elim _ _

/-- The inclusion of the split marked cube. -/
def inclSplitCube : onePiece (DefectPiece.cube d n true true) ⟶ collarAndCube h :=
  FormalUnion.incl (σ := fun _ : Fin 1 => 1) (b := collarAndCube h)
    fun _ _ _ => Subsingleton.elim _ _

/-- The union is the disjoint union of the collar and the split marked cube. -/
theorem isBinaryDisjointUnion_collarAndCube :
    IsBinaryDisjointUnion (FormalUnion.points (DefectPiece.points d n))
      (onePiece (DefectPiece.collarPiece h)) (onePiece (DefectPiece.cube d n true true))
      (collarAndCube h) (inclCollar h) (inclSplitCube h) := by
  let σ : Bool → Fin 1 → Fin 2 := fun b _ => bif b then 1 else 0
  have hσ : Function.Bijective fun p : Σ _ : Bool, Fin 1 => σ p.1 p.2 := by decide
  exact isBinaryDisjointUnion_of_bool
    (FormalUnion.isDisjointUnion_part (b := collarAndCube h) DefectPiece.continuous_comp σ hσ)

variable {h}

/-- A map of the collar that is a homotopy equivalence from cubes in the collar to plain cubes
in the marked cube is one on plain split cubes. -/
theorem exists_homotopyEquiv_comp_collar
    {c : DefectPiece.collarPiece h ⟶ DefectPiece.cube d n true false}
    (hc : ∀ k, ∃ E : ContinuousMap.HomotopyEquiv
        (Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h.le 1))) (plainUnion d n k ⟶ markedOne d n),
      ∀ g, (E.toFun g).1 = c.1.comp g)
    (M : MarkedCubes d n) (hM : ∀ i, M.marked i = false) :
    ∃ E : ContinuousMap.HomotopyEquiv (splitCubes M ⟶ onePiece (DefectPiece.collarPiece h))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom c := by
  obtain ⟨k, m⟩ := M
  obtain rfl : m = fun _ => false := funext hM
  let C := splitCubesHom (plainUnion d n k) (DefectPiece.collarPiece h) fun _ _ => rfl
  let J := splitCubesHom (plainUnion d n k) (DefectPiece.cube d n true false)
    fun hf => absurd hf Bool.false_ne_true
  let U : MarkedEmbeddings (plainUnion d n k) (DefectPiece.collarPiece h) ≃ₜ
      Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h.le 1)) :=
    { toFun := Subtype.val
      invFun := fun g => ⟨g, fun p => iff_of_false id fun hp => Bool.false_ne_true hp.1,
        fun _ hp => absurd hp.1 Bool.false_ne_true⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  obtain ⟨E, hE⟩ := hc k
  refine ⟨((C.trans U).toHomotopyEquiv.trans E).trans J.symm.toHomotopyEquiv, fun f => ?_⟩
  change J.symm (E.toFun (U (C f))) = _
  refine (Homeomorph.symm_apply_eq J).2 (Subtype.ext ?_)
  exact (hE _).trans (gluedEmb_comp f c).symm

/-- Composition with any morphism of the split marked cube is a homotopy equivalence on marked
split cubes. -/
theorem exists_homotopyEquiv_comp_splitCube
    (s : DefectPiece.cube d n true true ⟶ DefectPiece.cube d n true false)
    (M : MarkedCubes d n) (hM : ∀ i, M.marked i = true) :
    ∃ E : ContinuousMap.HomotopyEquiv (splitCubes M ⟶ onePiece (DefectPiece.cube d n true true))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom s := by
  let Y := splitCubesHom M (DefectPiece.cube d n true true) fun _ i => hM i
  let J := splitCubesHom M (DefectPiece.cube d n true false)
    fun hf => absurd hf Bool.false_ne_true
  have := contractibleSpace_markedOne d n
  let v : markedOne d n ⟶ markedOne d n := ⟨s.1, s.2.1, s.2.2.1⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined v (𝟙 (markedOne d n))
  let N : C(M ⟶ markedOne d n, M ⟶ markedOne d n) :=
    ⟨fun g => g ≫ v,
      (MarkedCubes.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)⟩
  have hN : N.Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun q => q.2 ≫ γ q.1
       continuous_toFun := (MarkedCubes.continuous_comp _ _ _).comp
         (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
       map_zero_left := fun g => congrArg (g ≫ ·) γ.source
       map_one_left := fun g => (congrArg (g ≫ ·) γ.target).trans (Category.comp_id g) }⟩
  let E : ContinuousMap.HomotopyEquiv (M ⟶ markedOne d n) (M ⟶ markedOne d n) :=
    ⟨N, ContinuousMap.id _, by rwa [ContinuousMap.id_comp], by rwa [ContinuousMap.comp_id]⟩
  refine ⟨(Y.toHomotopyEquiv.trans E).trans J.symm.toHomotopyEquiv, fun f => ?_⟩
  change J.symm (N (Y f)) = _
  refine (Homeomorph.symm_apply_eq J).2 ?_
  exact Subtype.ext (gluedEmb_comp f s).symm

/-! ### The weak equivalence -/

/-- A map between homotopy equivalences is one with the map at the other end. -/
theorem exists_homotopyEquiv_of_square {A A' B B' : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] (eA : ContinuousMap.HomotopyEquiv A A')
    (eB : ContinuousMap.HomotopyEquiv B B') (e' : ContinuousMap.HomotopyEquiv A' B') (f : C(A, B))
    (hf : ∀ x, eB.toFun (f x) = e'.toFun (eA.toFun x)) :
    ∃ e : ContinuousMap.HomotopyEquiv A B, e.toFun = f := by
  let E := (eA.trans e').trans eB.symm
  have h1 : E.toFun = (eB.invFun.comp eB.toFun).comp f := ContinuousMap.ext fun x =>
    congrArg eB.invFun (hf x).symm
  have hE : E.toFun.Homotopic f := by
    rw [h1]
    simpa only [ContinuousMap.id_comp] using eB.left_inv.comp (ContinuousMap.Homotopic.refl f)
  exact ⟨⟨f, E.invFun, (((ContinuousMap.Homotopic.refl E.invFun).comp hE.symm).trans E.left_inv),
    ((hE.symm.comp (.refl E.invFun)).trans E.right_inv)⟩, rfl⟩

/-- A morphism of split cubes to the collar and the split cube sends plain cubes to the collar
and marked ones to the cube. -/
theorem target_collarAndCube {M : MarkedCubes d n} (f : splitCubes M ⟶ collarAndCube h)
    (i : Fin M.card) : FormalUnion.target f i = bif M.marked i then 1 else 0 := by
  obtain ⟨j, v, hv⟩ : ∃ (j : Fin 2)
      (v : DefectPiece.cube d n (M.marked i) true ⟶ (collarAndCube h).atom j), f.1 i = ⟨j, v⟩ :=
    ⟨_, _, rfl⟩
  rw [FormalUnion.target, hv]
  fin_cases j
  · rw [show M.marked i = false from (DefectPiece.split_of_hom v rfl).2]
    rfl
  · rw [show M.marked i = true from (DefectPiece.split_of_hom v rfl).2]
    rfl

variable {M : MarkedCubes d n} {c : DefectPiece.collarPiece h ⟶ DefectPiece.cube d n true false}
  {l : Bool → ℕ} (τ : (Σ b, Fin (l b)) ≃ Fin M.card)
  (hτ : ∀ p, M.marked (τ p) = p.1)

include hτ in
/-- Morphisms of split cubes to the collar and the split cube are pairs of morphisms of the plain
ones to the collar and of the marked ones to the cube. -/
theorem exists_homeomorph_collarAndCube :
    ∃ G : (splitCubes (markPart (M := M) τ false) ⟶ onePiece (DefectPiece.collarPiece h)) ×
        (splitCubes (markPart (M := M) τ true) ⟶ onePiece (DefectPiece.cube d n true true)) ≃ₜ
        (splitCubes M ⟶ collarAndCube h),
      ∀ w, partIncl τ false ≫ G w = w.1 ≫ inclCollar h ∧
        partIncl τ true ≫ G w = w.2 ≫ inclSplitCube h := by
  have hu := isBinaryDisjointUnion_of_bool
    (FormalUnion.isDisjointUnion_part (b := splitCubes M) DefectPiece.continuous_comp
      (fun b c => τ ⟨b, c⟩) τ.bijective)
  have hlift : ∀ w : (splitCubes (markPart (M := M) τ false) ⟶
      onePiece (DefectPiece.collarPiece h)) ×
        (splitCubes (markPart (M := M) τ true) ⟶ onePiece (DefectPiece.cube d n true true)),
      ∃ g : splitCubes M ⟶ collarAndCube h, partIncl τ false ≫ g = w.1 ≫ inclCollar h ∧
        partIncl τ true ≫ g = w.2 ≫ inclSplitCube h := fun w =>
    hu.2.2.2.2 _ (w.1 ≫ inclCollar h) (w.2 ≫ inclSplitCube h) (FormalUnion.injective_map _)
      (FormalUnion.injective_map _) <| by
        rw [range_map_comp', range_map_comp']
        exact (isBinaryDisjointUnion_collarAndCube h).2.1.mono (image_subset_range _ _)
          (image_subset_range _ _)
  choose G hGl hGr using hlift
  have hρ : IsEmbedding fun g : splitCubes M ⟶ collarAndCube h =>
      (partIncl (M := M) τ false ≫ g, partIncl (M := M) τ true ≫ g) := hu.2.2.2.1 _
  have hGemb : IsEmbedding G := by
    refine hρ.of_comp_iff.1 ?_
    refine (congrArg IsEmbedding (funext fun w => ?_)).mpr
      ((FormalUnion.isEmbedding_comp_incl (b := collarAndCube h) (σ := fun _ : Fin 1 => (0 : Fin 2))
        DefectPiece.continuous_comp (fun _ _ _ => Subsingleton.elim _ _) _).prodMap
      (FormalUnion.isEmbedding_comp_incl (b := collarAndCube h) (σ := fun _ : Fin 1 => (1 : Fin 2))
        DefectPiece.continuous_comp (fun _ _ _ => Subsingleton.elim _ _) _))
    exact Prod.ext (hGl w) (hGr w)
  have hGsurj : Function.Surjective G := fun g => by
    have key : ∀ b c, FormalUnion.target (partIncl (M := M) τ b ≫ g) c = bif b then 1 else 0 :=
      fun b c => (target_collarAndCube g (τ ⟨b, c⟩)).trans (by rw [hτ])
    obtain ⟨x, hx⟩ := FormalUnion.exists_comp_incl_eq (b := collarAndCube h)
      (σ := fun _ : Fin 1 => 0) (fun _ _ _ => Subsingleton.elim _ _)
      (partIncl (M := M) τ false ≫ g) fun c => ⟨0, (key false c).symm⟩
    obtain ⟨y, hy⟩ := FormalUnion.exists_comp_incl_eq (b := collarAndCube h)
      (σ := fun _ : Fin 1 => 1) (fun _ _ _ => Subsingleton.elim _ _)
      (partIncl (M := M) τ true ≫ g) fun c => ⟨0, (key true c).symm⟩
    exact ⟨(x, y), hρ.injective (Prod.ext ((hGl (x, y)).trans hx) ((hGr (x, y)).trans hy))⟩
  exact ⟨hGemb.toHomeomorphOfSurjective hGsurj, fun w => ⟨hGl w, hGr w⟩⟩

include hτ in
/-- Out of a union of split cubes with numbered plain and marked parts, composition with a map
of the collar and the split cube is a homotopy equivalence when its collar component is one on
plain cubes. -/
theorem exists_homotopyEquiv_comp_collarAndCube
    (m : collarAndCube h ⟶ onePiece (DefectPiece.cube d n true false))
    (hm : inclCollar h ≫ m = onePieceHom c)
    (hc : ∀ M : MarkedCubes d n, (∀ i, M.marked i = false) → ∃ E : ContinuousMap.HomotopyEquiv
        (splitCubes M ⟶ onePiece (DefectPiece.collarPiece h))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom c) :
    ∃ E : ContinuousMap.HomotopyEquiv (splitCubes M ⟶ collarAndCube h)
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ m := by
  have hC := FormalUnion.continuous_comp (UA := DefectPiece.points d n) DefectPiece.continuous_comp
  obtain ⟨G, hG⟩ := exists_homeomorph_collarAndCube (h := h) τ hτ
  obtain ⟨R, hR⟩ := exists_homotopyEquiv_restrict_splitCubes τ hτ
  obtain ⟨Ec, hEc⟩ := hc (markPart τ false) fun i => hτ ⟨false, i⟩
  obtain ⟨s, hs⟩ : ∃ s, inclSplitCube h ≫ m = onePieceHom s :=
    ⟨((inclSplitCube h ≫ m).1 0).2, Subtype.ext (funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      exact Sigma.ext (Subsingleton.elim (α := Fin 1) _ _) HEq.rfl)⟩
  obtain ⟨En, hEn⟩ := exists_homotopyEquiv_comp_splitCube s (markPart τ true)
    fun i => hτ ⟨true, i⟩
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_of_square G.symm.toHomotopyEquiv R (Ec.prodCongr En)
    ⟨fun f => f ≫ m,
      (hC _ _ _).comp (continuous_id.prodMk continuous_const)⟩ fun g => by
    obtain ⟨w, rfl⟩ := G.surjective g
    change R.toFun (G w ≫ m) = (Ec.prodCongr En).toFun (G.symm (G w))
    rw [hR, G.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) (hG w).1).trans
        ((Category.assoc _ _ _).trans (congrArg (w.1 ≫ ·) hm)))).trans
        (hEc w.1).symm
    · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) (hG w).2).trans
        ((Category.assoc _ _ _).trans (congrArg (w.2 ≫ ·) hs)))).trans
        (hEn w.2).symm
  exact ⟨E, fun f => DFunLike.congr_fun hE f⟩

/-- **A collar beside a split marked cube.**  Out of unions of split cubes, composition with a
map of the collar and the split cube into one marked cube is a homotopy equivalence when its
collar component is a homotopy equivalence on plain split cubes. -/
theorem exists_homotopyEquiv_comp_of_inclCollar
    (m : collarAndCube h ⟶ onePiece (DefectPiece.cube d n true false))
    (hm : inclCollar h ≫ m = onePieceHom c)
    (hc : ∀ M : MarkedCubes d n, (∀ i, M.marked i = false) → ∃ E : ContinuousMap.HomotopyEquiv
        (splitCubes M ⟶ onePiece (DefectPiece.collarPiece h))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom c)
    (a : DefectUnion d n) (ha : DefectUnion.All DefectPiece.IsSplitDisk a) :
    ∃ E : ContinuousMap.HomotopyEquiv (a ⟶ collarAndCube h)
        (a ⟶ onePiece (DefectPiece.cube d n true false)), ∀ f, E.toFun f = f ≫ m := by
  have hC := FormalUnion.continuous_comp (UA := DefectPiece.points d n) DefectPiece.continuous_comp
  choose μ θ using ha
  obtain ⟨k, atom⟩ := a
  let φ : (⟨k, atom⟩ : DefectUnion d n) ≅ splitCubes ⟨k, μ⟩ :=
    FormalUnion.isoOfAtoms fun i => (θ i).some
  let τ := (Equiv.sigmaCongrRight fun b => (Fintype.equivFin {i // μ i = b}).symm).trans
    (Equiv.sigmaFiberEquiv μ)
  obtain ⟨E₀, hE₀⟩ := exists_homotopyEquiv_comp_collarAndCube (h := h)
    (M := ⟨k, μ⟩) τ (fun p => ((Fintype.equivFin {i // μ i = p.1}).symm p.2).2) m hm hc
  let pre : ∀ Z, ((⟨k, atom⟩ : DefectUnion d n) ⟶ Z) ≃ₜ (splitCubes ⟨k, μ⟩ ⟶ Z) := fun Z =>
    { toFun := fun f => φ.inv ≫ f
      invFun := fun f => φ.hom ≫ f
      left_inv := fun f => φ.hom_inv_id_assoc f
      right_inv := fun f => φ.inv_hom_id_assoc f
      continuous_toFun := (hC _ _ _).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hC _ _ _).comp (continuous_const.prodMk continuous_id) }
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_of_square (pre _).toHomotopyEquiv
    (pre _).toHomotopyEquiv E₀
    ⟨fun f => f ≫ m,
      (hC _ _ _).comp (continuous_id.prodMk continuous_const)⟩
    fun f => (Category.assoc φ.inv f (m)).symm.trans (hE₀ _).symm
  exact ⟨E, fun f => DFunLike.congr_fun hE f⟩

/-- Composition with such a map is a weak equivalence of singular simplicial sets. -/
theorem isWeakEquivalence_comp_of_inclCollar
    (m : collarAndCube h ⟶ onePiece (DefectPiece.cube d n true false))
    (hm : inclCollar h ≫ m = onePieceHom c)
    (hc : ∀ M : MarkedCubes d n, (∀ i, M.marked i = false) → ∃ E : ContinuousMap.HomotopyEquiv
        (splitCubes M ⟶ onePiece (DefectPiece.collarPiece h))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom c)
    (a : DefectUnion d n) (ha : DefectUnion.All DefectPiece.IsSplitDisk a) :
    Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun f => f ≫ m,
        (FormalUnion.continuous_comp DefectPiece.continuous_comp a _ _).comp
          (continuous_id.prodMk continuous_const)⟩ :
        C(a ⟶ collarAndCube h, a ⟶ onePiece (DefectPiece.cube d n true false))))) := by
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_comp_of_inclCollar m hm hc a ha
  rw [← show E.toFun = ⟨fun f => f ≫ m,
    (FormalUnion.continuous_comp DefectPiece.continuous_comp a _ _).comp
      (continuous_id.prodMk continuous_const)⟩ from ContinuousMap.ext hE]
  exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (a ⟶ collarAndCube h))
    (Y := TopCat.of (a ⟶ onePiece (DefectPiece.cube d n true false))) E

end FieldTheoryResults.DefectTriple

end

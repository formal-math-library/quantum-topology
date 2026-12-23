/-
The tautological maps to all images of a vertex exist and are bijective.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.Tautological

/-!
# Tautological isomorphisms

A biholomorphism of surfaces is the conjugation followed by an antiholomorphic map.  So when it
is the identification of a diagram with its image under the identity of the manifold, the image is
a conjugate of the conjugate diagram: the generators of each `Spin^c` structure correspond and
have the same coefficients in the differentials.  With the isomorphism to the carried vertex this
gives, for every based diffeomorphism and every image of a vertex, the tautological isomorphism.

## Main results

* `FloerAnalysis.IntertwinesPaths.symm`: paths intertwined backwards.
* `FloerAnalysis.IsImageDiagram.isConjugateDiagram`: an image as a conjugate of the conjugate.
* `FloerAnalysis.exists_isTautologicalMap`: the tautological isomorphism.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer HeegaardFloer.Conjugation Topology

noncomputable section

namespace HeegaardFloer.IsAntiholomorphic

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [TopologicalSpace S'']
  [ChartedSpace ℂ S''] [RiemannSurface S''] {h : S → S'} {k : S' → S''}

omit [RiemannSurface S] in
/-- An antiholomorphic map followed by a holomorphic one is antiholomorphic. -/
theorem mdifferentiable_comp_antiholomorphic (hh : IsAntiholomorphic h)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) : IsAntiholomorphic (k ∘ h) := by
  refine ⟨(ModuliTransport.contMDiff_real (FloerAnalysis.Transport.contMDiff_omega hk)).comp hh.1,
    fun p v => ?_⟩
  have hd := Conjugation.hasMFDerivAt_real (hk (h p))
  rw [mfderiv_comp p hd.mdifferentiableAt (hh.1.mdifferentiableAt (by simp)), hd.mfderiv]
  set A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) k (h p)
  set w : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p v with hw
  show A (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p (Complex.I * v)) = -(Complex.I * A w)
  rw [hh.2 p v, map_neg, ← smul_eq_mul, map_smul, smul_eq_mul]

end HeegaardFloer.IsAntiholomorphic

namespace FloerAnalysis

/-- Paths intertwined along a homeomorphism are intertwined backwards along its inverse. -/
theorem IntertwinesPaths.symm {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} {h : S ≃ₜ S'}
    {J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
    (hJ : IntertwinesPaths h J J')
    (hh : ∃ F : SymmetricProductSpace S n ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n' → ℂ)⟯
      SymmetricProductSpace S' n', ∀ x, Carries h x (F x)) :
    IntertwinesPaths h.symm J' J := by
  obtain ⟨G, hG, hGJ⟩ := hJ
  obtain ⟨F, hF⟩ := hh
  obtain rfl : G = F := eq_of_forall_carries hG hF
  refine ⟨F.symm, fun y => ?_, fun r hr y v => ?_⟩
  · have e := (hF (F.symm y)).symm
    rwa [show F (F.symm y) = y from F.apply_symm_apply y] at e
  · obtain ⟨x, rfl⟩ := F.surjective y
    set L := F.mfderivToContinuousLinearEquiv (by simp) x with hL
    have hs : ∀ w, mfderiv 𝓘(ℝ, Fin n' → ℂ) 𝓘(ℝ, Fin n → ℂ) F.symm (F x) (L w) = w := fun w => by
      have hcomp := mfderiv_comp x (F.symm.mdifferentiable (by simp) (F x))
        (F.mdifferentiable (by simp) x)
      rw [show (⇑F.symm ∘ ⇑F) = id from funext F.symm_apply_apply, mfderiv_id] at hcomp
      exact (DFunLike.congr_fun hcomp w).symm
    obtain ⟨w, rfl⟩ := L.surjective v
    have key : J' r (F x) (L w) = L (J r x w) := (hGJ r hr x w).symm
    show mfderiv 𝓘(ℝ, Fin n' → ℂ) 𝓘(ℝ, Fin n → ℂ) F.symm (F x) (J' r (F x) (L w)) =
      J r (F.symm (F x)) (mfderiv 𝓘(ℝ, Fin n' → ℂ) 𝓘(ℝ, Fin n → ℂ) F.symm (F x) (L w))
    rw [key, hs, hs]
    exact (congrArg (fun y => (J r y w : Fin n → ℂ)) (F.symm_apply_apply x)).symm

variable {X X' : BasedThreeManifold}

/-- An image of a diagram under the identity of the manifold is a conjugate of its conjugate. -/
theorem IsImageDiagram.isConjugateDiagram {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ D'.Surface}
    (hI : IsImageDiagram (BasedDiffeomorphism.id X).toDiffeomorph D D' h)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    IsConjugateDiagram (conjugateDiagram D) D' ((conjugateHomeomorph D).symm.trans h) := by
  obtain ⟨g, l, u, c, a, b, z⟩ := hI
  have hid : ∀ A : Set X.carrier, (BasedDiffeomorphism.id X).toDiffeomorph '' A = A :=
    fun A => image_id A
  refine ⟨g, l.symm.trans (hid _), u.symm.trans (hid _),
    funext fun q => congrFun c ((conjugateHomeomorph D).symm q),
    (isAntiBiholomorphic_conjugateHomeomorph D).symm.apply.mdifferentiable_comp_antiholomorphic hh,
    ?_, ?_, z⟩
  · exact a.symm.trans (congrArg range (funext fun i => hid _))
  · exact b.symm.trans (congrArg range (funext fun i => hid _))

variable {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}

/-- **To every image under the identity of the manifold there is a tautological isomorphism.** -/
theorem exists_isTautologicalMap_id {n n' : FloerVertex X f s}
    (htr : n.IsImage (BasedDiffeomorphism.id X) n') :
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsTautologicalMap (BasedDiffeomorphism.id X) f s s n.diagram n.path n'.diagram n'.path m ∧
        Function.Bijective m := by
  obtain ⟨h, hI, h1, h2, hJ⟩ := htr
  have hc := isConjugateDiagram_conjugateDiagram n.diagram
  have hk := hI.isConjugateDiagram h1
  obtain ⟨e₁, he₁⟩ := hc.exists_matching (s := s) rfl (conj_conj_class s)
  obtain ⟨e₂, he₂⟩ := hk.exists_matching (s := SmoothEulerStructure.conj s) (conj_conj_class s) rfl
  set e := e₁.trans e₂ with hedef
  have hcar : ∀ x, Carries h x.1.1 (e x).1.1 := fun x => by
    have := ((he₁ x _).2 rfl).comp ((he₂ (e₁ x) _).2 rfl)
    have ec : ((conjugateHomeomorph n.diagram).symm.trans h) ∘ (conjugateHomeomorph n.diagram) =
        h := funext fun q => by simp
    rwa [ec] at this
  have he : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s),
      Carries h x.1.1 y.1.1 ↔ y = e x := fun x y =>
    ⟨fun hxy => Subtype.ext (Subtype.ext (Carries.unique hxy (hcar x))), fun hy => hy ▸ hcar x⟩
  let J₁ := conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path
  have hJ₁ := intertwinesPaths_conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path
  have hF := exists_diffeomorph_carries (isAntiBiholomorphic_conjugateHomeomorph n.diagram)
    (n := n.diagram.genus + 1 - 1) (n' := (conjugateDiagram n.diagram).genus + 1 - 1) rfl
  have hJ₂ : IntertwinesPaths ((conjugateHomeomorph n.diagram).symm.trans h) J₁
      fun r x => -n'.path (1 - r) x := by
    have hG := exists_diffeomorph_carries_of_mdifferentiable (n := n.diagram.genus + 1 - 1)
      (n' := n'.diagram.genus + 1 - 1) h1 h2 (by rw [hI.1])
    obtain ⟨F, hF'⟩ := hF
    have := (hJ₁.symm ⟨F, hF'⟩).reverse.comp hJ.reverse ⟨F.symm, fun y => by
      have e := (hF' (F.symm y)).symm
      rwa [show F (F.symm y) = y from F.apply_symm_apply y] at e⟩ hG
    simp only [neg_neg, sub_sub_cancel] at this
    exact this
  have hacp := isAlmostComplexPath_conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram)
    n.mem_generic.1.1
  have hcount : ∀ (x y : n.diagram.spinGenerators s) k,
      levelCount SymmetricProductSpace.mk (Set.range ∘ n'.diagram.lower)
          (Set.range ∘ n'.diagram.upper) n'.diagram.basepoint n'.path (e x).1.1 (e y).1.1 k =
        levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
          (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 k := fun x y k =>
    (hk.levelCount_eq hacp n'.mem_generic.1.1 hJ₂ ((he₂ (e₁ x) _).2 rfl)
      ((he₂ (e₁ y) _).2 rfl) k).trans
      (hc.levelCount_eq n.mem_generic.1.1 hacp hJ₁ ((he₁ x _).2 rfl) ((he₁ y _).2 rfl) k)
  have key : ∀ {G G' : Type} (e : G ≃ G') (cG : G → G → ℤ → ZMod 2) (cG' : G' → G' → ℤ → ZMod 2),
      (∀ x y k, cG' (e x) (e y) k = cG x y k) →
      ∃ m, InducesOnHomology (cG := cG) (cG' := cG')
        (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id : G × f.levels → G' × f.levels)) m := by
    intro G G' e cG cG' hc'
    refine exists_inducesOnHomology (levelMap_comp_lmapDomain e e hc' f.levels).symm ?_
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [LinearMap.comp_apply, lowerLevel, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single, map_smul, Prod.map_snd, id_eq,
      Prod.map_fst]
    split_ifs with hl <;> simp
  obtain ⟨m, hm⟩ : ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id :
        n.diagram.spinGenerators s × f.levels → n'.diagram.spinGenerators s × f.levels)) m :=
    key e
      (fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1)
      (fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ n'.diagram.lower)
        (Set.range ∘ n'.diagram.upper) n'.diagram.basepoint n'.path x.1.1 y.1.1) hcount
  obtain ⟨m', hm'⟩ : ∃ m : n'.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup, InducesOnHomology
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e.symm id :
        n'.diagram.spinGenerators s × f.levels → n.diagram.spinGenerators s × f.levels)) m :=
    key e.symm
      (fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ n'.diagram.lower)
        (Set.range ∘ n'.diagram.upper) n'.diagram.basepoint n'.path x.1.1 y.1.1)
      (fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1) fun x y k => by
      have := (hcount (e.symm x) (e.symm y) k).symm
      simpa using this
  have hid : ∀ {G G' : Type} (e : G ≃ G'),
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e.symm id : G' × f.levels → G × f.levels) ∘ₗ
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id : G × f.levels → G' × f.levels) =
      LinearMap.id := fun {G G'} e => by
    rw [← Finsupp.lmapDomain_comp, Prod.map_comp_map, Equiv.symm_comp_self, Function.comp_id,
      Prod.map_id, Finsupp.lmapDomain_id]
  have h₁ := hm'.comp hm
  rw [hid e] at h₁
  have h₂ := hm.comp hm'
  have := hid e.symm
  rw [Equiv.symm_symm] at this
  rw [this] at h₂
  refine ⟨m, ⟨BasedDiffeomorphism.pushesForward_id s, h, ⟨hI, h1, h2, hJ⟩, ?_⟩,
    Function.bijective_iff_has_inverse.2 ⟨m', fun x => LinearMap.congr_fun
      (h₁.unique InducesOnHomology.id) x, fun x => LinearMap.congr_fun
      (h₂.unique InducesOnHomology.id) x⟩⟩
  exact (congrArg (InducesOnHomology · m) (levelMap_pointCoefficient_equiv e he f.levels)).mpr hm

/-- **To every image of a vertex under a based diffeomorphism there is a tautological
isomorphism.** -/
theorem exists_isTautologicalMap {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s')
    {n : FloerVertex X f s} {n' : FloerVertex X' f s'} (h : n.IsImage d n') :
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup,
      IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m ∧ Function.Bijective m := by
  obtain ⟨m, hm, hb⟩ := exists_isTautologicalMap_id
    ((FloerVertex.isImage_push_iff hs).2
      (show n.IsImage ((BasedDiffeomorphism.id X').comp d) n' by
        rwa [BasedDiffeomorphism.id_comp]))
  have hm' := IsTautologicalMap.comp_pushEquiv hs hm
  rw [BasedDiffeomorphism.id_comp] at hm'
  exact ⟨_, hm', hb.comp (n.pushEquiv hs).bijective⟩

end FloerAnalysis

end

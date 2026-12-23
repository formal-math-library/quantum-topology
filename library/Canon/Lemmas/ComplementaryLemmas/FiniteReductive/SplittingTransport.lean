import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Canon.RepresentationTheory.FiniteReductive.Automorphism

/-!
# A splitting with another copy of the root datum

A splitting of a reductive group with the root datum `(X, Φ, Y, Φ^∨)` can be rewritten along isomorphisms
of `X` and `Y` with other groups.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

section Base

variable {ι X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {R : RootDatum ι X Y} (R' : RootDatum ι X' Y') (a : X ≃ₗ[ℤ] X') (c : Y ≃ₗ[ℤ] Y')
  (ha : ∀ i, R'.root i = a (R.root i)) (hc : ∀ i, R'.coroot i = c (R.coroot i)) (b : R.Base)

/-- A base of the roots, along isomorphisms that match the roots and the coroots. -/
def baseMap : R'.Base where
  support := b.support
  linearIndepOn_root := by
    have h : (R'.root : ι → X') = a ∘ R.root := funext ha
    rw [h]
    exact b.linearIndepOn_root.map_injOn (a : X →ₗ[ℤ] X') a.injective.injOn
  linearIndepOn_coroot := by
    have h : (R'.coroot : ι → Y') = c ∘ R.coroot := funext hc
    rw [h]
    exact b.linearIndepOn_coroot.map_injOn (c : Y →ₗ[ℤ] Y') c.injective.injOn
  root_mem_or_neg_mem i := by
    have h : R'.root '' b.support = a '' (R.root '' b.support) := by
      rw [Set.image_image]
      exact Set.image_congr fun i _ => ha i
    have h1 : AddSubmonoid.closure (R'.root '' b.support) =
        (AddSubmonoid.closure (R.root '' b.support)).map (a : X →+ X') := by
      rw [AddMonoidHom.map_mclosure, h]
      rfl
    rw [h1, ha, ← map_neg]
    exact (b.root_mem_or_neg_mem i).imp (AddSubmonoid.mem_map_of_mem (a : X →+ X'))
      (AddSubmonoid.mem_map_of_mem (a : X →+ X'))
  coroot_mem_or_neg_mem i := by
    have h : R'.coroot '' b.support = c '' (R.coroot '' b.support) := by
      rw [Set.image_image]
      exact Set.image_congr fun i _ => hc i
    have h1 : AddSubmonoid.closure (R'.coroot '' b.support) =
        (AddSubmonoid.closure (R.coroot '' b.support)).map (c : Y →+ Y') := by
      rw [AddMonoidHom.map_mclosure, h]
      rfl
    rw [h1, hc, ← map_neg]
    exact (b.coroot_mem_or_neg_mem i).imp (AddSubmonoid.mem_map_of_mem (c : Y →+ Y'))
      (AddSubmonoid.mem_map_of_mem (c : Y →+ Y'))

theorem isPos_baseMap (i : ι) : (baseMap R' a c ha hc b).IsPos i ↔ b.IsPos i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have h1 : R'.root i = ∑ j ∈ (baseMap R' a c ha hc b).support, f j • R'.root j := by
    rw [ha, hf, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, ha]
  rw [RootPairing.Base.isPos_iff, RootPairing.Base.isPos_iff, RootPairing.Base.height_eq_sum hf,
    RootPairing.Base.height_eq_sum h1]
  rfl

end Base

section Splitting

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X X' : Type*}
  [AddCommGroup X] [AddCommGroup X'] (f : H →ₐ[k] AddMonoidAlgebra k X) (a : X ≃+ X')

/-- The torus with other names for its characters. -/
def renameTorus : H →ₐ[k] AddMonoidAlgebra k X' :=
  (AddMonoidAlgebra.mapDomainAlgHom k k (a : X →+ X')).comp f

theorem torusPoint_renameTorus {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative X' →* R) :
    torusPoint (renameTorus f a) t = torusPoint f (t.comp (a : X →+ X').toMultiplicative) := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
  change AddMonoidAlgebra.lift k R X' t (AddMonoidAlgebra.mapDomain a (f h)) =
    AddMonoidAlgebra.lift k R X (t.comp (a : X →+ X').toMultiplicative) (f h)
  generalize f h = b
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, AddMonoidAlgebra.mapDomain_add]
  | single x r => simp

variable {f} in
theorem isRootHom_renameTorus {α : X} {u : H →ₐ[k] Polynomial k} (h : IsRootHom f α u) :
    IsRootHom (renameTorus f a) (a α) u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  let g : Polynomial (AddMonoidAlgebra k X) →ₐ[k] Polynomial (AddMonoidAlgebra k X') :=
    Polynomial.mapAlgHom (AddMonoidAlgebra.mapDomainAlgHom k k (a : X →+ X'))
  have hg (x : X) : g (universalTorusPoint k X (.ofAdd x)) = universalTorusPoint k X' (.ofAdd (a x)) := by
    change g (Polynomial.C (AddMonoidAlgebra.single x 1)) = Polynomial.C (AddMonoidAlgebra.single (a x) 1)
    simp [g]
  have hg' : (universalTorusPoint k X').comp (a : X →+ X').toMultiplicative =
      (g : _ →* _).comp (universalTorusPoint k X) := MonoidHom.ext fun x => (hg x).symm
  have hX : g Polynomial.X = Polynomial.X := by simp [g]
  have h4 := congrArg (pointsMap k H g) h3
  rwa [map_mul, map_mul, map_inv, pointsMap_torusPoint, pointsMap_rootPoint, pointsMap_rootPoint, map_mul,
    hX, hg, ← hg', ← torusPoint_renameTorus] at h4

theorem bigCellMap_renameTorus {ι : Type*} (u : ι → (H →ₐ[k] Polynomial k)) (lneg lpos : List ι) :
    bigCellMap (renameTorus f a) u lneg lpos =
      (MvPolynomial.mapAlgHom (AddMonoidAlgebra.mapDomainAlgHom k k (a : X →+ X'))).comp
        (bigCellMap f u lneg lpos) := by
  let g : MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] MvPolynomial ι (AddMonoidAlgebra k X') :=
    MvPolynomial.mapAlgHom (AddMonoidAlgebra.mapDomainAlgHom k k (a : X →+ X'))
  have hX (i : ι) : g (MvPolynomial.X i) = MvPolynomial.X i := by simp [g]
  have h1 (l : List ι) : pointsMap k H g (l.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod =
      (l.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod := by
    rw [map_list_prod, List.map_map]
    congr 2
    funext i
    rw [Function.comp_apply, pointsMap_rootPoint, hX]
  have h2 : ((MvPolynomial.C : AddMonoidAlgebra k X' →+* MvPolynomial ι _).toMonoidHom.comp
      (AddMonoidAlgebra.of k X')).comp (a : X →+ X').toMultiplicative =
      (g : MvPolynomial ι (AddMonoidAlgebra k X) →* MvPolynomial ι (AddMonoidAlgebra k X')).comp
        ((MvPolynomial.C : AddMonoidAlgebra k X →+* MvPolynomial ι _).toMonoidHom.comp
          (AddMonoidAlgebra.of k X)) := MonoidHom.ext fun x => by
    change MvPolynomial.C (AddMonoidAlgebra.single (a x.toAdd) 1) =
      g (MvPolynomial.C (AddMonoidAlgebra.single x.toAdd 1))
    simp [g]
  have h3 : (lneg.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod *
      torusPoint (renameTorus f a) ((MvPolynomial.C : AddMonoidAlgebra k X' →+* _).toMonoidHom.comp
        (AddMonoidAlgebra.of k X')) * (lpos.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod =
      pointsMap k H g ((lneg.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod *
        torusPoint f ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp
          (AddMonoidAlgebra.of k X)) * (lpos.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod) := by
    rw [map_mul, map_mul, h1, h1, pointsMap_torusPoint, torusPoint_renameTorus, h2]
  exact congrArg (fun x : Points k H _ => x.val.ofConv) h3

variable {ι Y Y' : Type*} [Finite ι] [AddCommGroup Y] [AddCommGroup Y'] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] [Module.Finite ℤ X'] [Module.Finite ℤ Y']

/-- A splitting along isomorphisms that match the roots and the coroots. -/
def renameSplitting (G : SplitReductiveGroup k H ι X Y) (R : RootDatum ι X' Y') (a : X ≃ₗ[ℤ] X')
    (c : Y ≃ₗ[ℤ] Y') (hac : ∀ x y, R.toLinearMap (a x) (c y) = G.rootDatum.toLinearMap x y)
    (ha : ∀ i, R.root i = a (G.rootDatum.root i)) (hc : ∀ i, R.coroot i = c (G.rootDatum.coroot i)) :
    SplitReductiveGroup k H ι X' Y' where
  rootDatum := R
  torus := (AddMonoidAlgebra.mapDomainBialgHom k (a : X →+ X')).comp G.torus
  torus_surjective :=
    (AddMonoidAlgebra.domCongr k k a.toAddEquiv).surjective.comp G.torus_surjective
  exists_rootHom := by
    obtain ⟨u, h1, h2, b, lneg, lpos, h3, h4, h5, h6, h7, d, h8, h9⟩ := G.exists_rootHom
    have hperm (i : ι) : R.reflectionPerm i i = G.rootDatum.reflectionPerm i i := by
      apply R.root.injective
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ha, ha,
        RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg]
    have e : ((((AddMonoidAlgebra.mapDomainBialgHom k (a : X →+ X')).comp G.torus) :
        H →ₐc[k] AddMonoidAlgebra k X') : H →ₐ[k] AddMonoidAlgebra k X') =
        renameTorus (G.torus : H →ₐ[k] AddMonoidAlgebra k X) a.toAddEquiv := rfl
    let g := MvPolynomial.mapAlgEquiv ι (AddMonoidAlgebra.domCongr k k a.toAddEquiv)
    have hg (x : MvPolynomial ι (AddMonoidAlgebra k X)) :
        MvPolynomial.mapAlgHom (AddMonoidAlgebra.mapDomainAlgHom k k (a.toAddEquiv : X →+ X')) x = g x := rfl
    refine ⟨u, fun i => ?_, fun i => ?_, baseMap R a c ha hc b, lneg, lpos, h3, h4, fun i => ?_, fun i => ?_,
      ?_⟩
    · rw [e, ha]
      exact isRootHom_renameTorus a.toAddEquiv (h1 i)
    · rw [e, hperm, h2, torusPoint_renameTorus]
      congr 1
      refine MonoidHom.ext fun x => ?_
      change (universalUnit k ^ G.rootDatum.coroot' i x.toAdd : (LaurentPolynomial k)ˣ).val =
        (universalUnit k ^ R.coroot' i (a x.toAdd) : (LaurentPolynomial k)ˣ).val
      congr 2
      exact ((congrArg (R.toLinearMap (a x.toAdd)) (hc i)).trans (hac _ _)).symm
    · rw [h5, isPos_baseMap]
    · rw [h6, isPos_baseMap]
    · rw [e, bigCellMap_renameTorus]
      refine ⟨g.injective.comp h7, d, h8.map g, fun x => ?_⟩
      obtain ⟨h, n, hn⟩ := h9 (g.symm x)
      refine ⟨h, n, ?_⟩
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hg, hg, ← hn, map_mul, map_pow, AlgEquiv.apply_symm_apply]

end Splitting

section Automorphism

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X : Type*}
  [AddCommGroup X]

theorem rootPoint_comp (u : H →ₐ[k] Polynomial k) (ψ : H →ₐc[k] H) {R : Type*} [CommRing R]
    [Algebra k R] (x : R) :
    rootPoint (u.comp (ψ : H →ₐ[k] H)) x = pointsComap ψ R (rootPoint u x) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

theorem torusPoint_comp (f : H →ₐ[k] AddMonoidAlgebra k X) (ψ : H →ₐc[k] H) {R : Type*} [CommRing R]
    [Algebra k R] (t : Multiplicative X →* R) :
    torusPoint (f.comp (ψ : H →ₐ[k] H)) t = pointsComap ψ R (torusPoint f t) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

theorem bigCellMap_comp (f : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (ψ : H →ₐc[k] H) (lneg lpos : List ι) :
    bigCellMap (f.comp (ψ : H →ₐ[k] H)) (fun i => (u i).comp (ψ : H →ₐ[k] H)) lneg lpos =
      (bigCellMap f u lneg lpos).comp (ψ : H →ₐ[k] H) := by
  have h1 (l : List ι) : (l.map fun i => rootPoint ((u i).comp (ψ : H →ₐ[k] H))
        (MvPolynomial.X i : MvPolynomial ι (AddMonoidAlgebra k X))).prod =
      pointsComap ψ _ (l.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod := by
    simp only [map_list_prod, List.map_map, rootPoint_comp]
    rfl
  rw [bigCellMap, h1, h1, torusPoint_comp, ← map_mul, ← map_mul]
  rfl

variable {Y : Type*} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- The image of a splitting under an automorphism of the group with the comorphism `ψ`. -/
def comapSplitting (G : SplitReductiveGroup k H ι X Y) {ψ ψ' : H →ₐc[k] H}
    (h : ψ.comp ψ' = BialgHom.id k H) (h' : ψ'.comp ψ = BialgHom.id k H) :
    SplitReductiveGroup k H ι X Y where
  rootDatum := G.rootDatum
  torus := G.torus.comp ψ
  torus_surjective := G.torus_surjective.comp fun a => ⟨ψ' a, DFunLike.congr_fun h a⟩
  exists_rootHom := by
    obtain ⟨u, h1, h2, b, lneg, lpos, h3, h4, h5, h6, h7, d, h8, h9⟩ := G.exists_rootHom
    have hs : Function.Surjective ψ := fun a => ⟨ψ' a, DFunLike.congr_fun h a⟩
    have hi : Function.Injective ψ := fun a b hab =>
      (DFunLike.congr_fun h' a).symm.trans ((congrArg ψ' hab).trans (DFunLike.congr_fun h' b))
    have e : ((G.torus.comp ψ : H →ₐc[k] AddMonoidAlgebra k X) : H →ₐ[k] AddMonoidAlgebra k X) =
        (G.torus : H →ₐ[k] AddMonoidAlgebra k X).comp (ψ : H →ₐ[k] H) := rfl
    refine ⟨fun i => (u i).comp (ψ : H →ₐ[k] H), fun i => ?_, fun i => ?_, b, lneg, lpos, h3, h4, h5, h6,
      ?_⟩
    · obtain ⟨h10, h11, h12⟩ := h1 i
      refine ⟨h10.comp hs, ?_, ?_⟩
      · simp only [rootPoint_comp, h11, map_mul]
      · have h13 := congrArg (pointsComap ψ _) h12
        rw [map_mul, map_mul, map_inv] at h13
        rw [rootPoint_comp, rootPoint_comp, ← h13, e, torusPoint_comp]
    · have h13 := congrArg (pointsComap ψ _) (h2 i)
      simp only [map_mul, map_inv] at h13
      rw [e, torusPoint_comp, ← h13]
      simp only [rootPoint_comp]
    · rw [e, bigCellMap_comp]
      obtain ⟨d', rfl⟩ := hs d
      refine ⟨h7.comp hi, d', h8, fun x => ?_⟩
      obtain ⟨a, n, hn⟩ := h9 x
      obtain ⟨a', rfl⟩ := hs a
      exact ⟨a', n, hn⟩

end Automorphism

end ComplementaryLemmas

end

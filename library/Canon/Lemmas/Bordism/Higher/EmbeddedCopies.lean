import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.CollarUnique

/-!
# Cuts, uniqueness of embedded copies, and functors that send manifolds to them

The midpoints of the intervals of a vertex are cutting points. What is embedded at a vertex is
determined up to diffeomorphisms over the embeddings. If a functor reads fibres and slabs off the
looped bordisms, or off the bordisms cut along one direction, and composes with `E` to `H`, then `E`
sends manifolds and bordisms to their embedded copies as seen by `H`, and this passes along
isomorphisms and along functors out of the target.

## Main results

* `HigherBord.PBordGamma.midpoint_mem_cutInterval`
* `HigherBord.PBordGamma.IsEmbeddedBordism.mk_eq`
* `HigherBord.SendsToEmbeddedCopies.of_fibres`,
  `HigherBord.IsMidpointFibreFunctor.sendsToEmbeddedCopies`
* `HigherBord.SendsToEmbeddedCopies.comp`, `HigherBord.SendsToEmbeddedCopies.of_iso`
-/

open CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

namespace PBordGamma

section Cuts

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
  {p : (((PBordGamma n d).obj m).obj K) _⦋0⦌} {i : Fin d}

/-- The first midpoint is not above the last. -/
theorem midpoint_zero_le_last : midpoint p i 0 ≤ midpoint p i (Fin.last _) := by
  have ha := (intervals p i).a_mono 0 (Fin.last _) (Fin.zero_le _) (ExtSimplex.vertex 0)
  have hb := (intervals p i).b_mono 0 (Fin.last _) (Fin.zero_le _) (ExtSimplex.vertex 0)
  unfold midpoint
  linarith

/-- The points inside an interval are cutting points. -/
theorem mem_cutInterval_of_mem_Ioo {j : Fin ((K.unop i).len + 1)} {t : ℝ}
    (h : t ∈ Set.Ioo ((intervals p i).a j (ExtSimplex.vertex 0))
      ((intervals p i).b j (ExtSimplex.vertex 0))) : t ∈ cutInterval p i j :=
  ⟨⟨h.1.le, h.2.le⟩, ((intervals p i).a_mono 0 j (Fin.zero_le _) _).trans_lt h.1,
    h.2.trans_le ((intervals p i).b_mono j _ (Fin.le_last _) _)⟩

/-- The midpoints of the intervals are cutting points. -/
theorem midpoint_mem_cutInterval (j : Fin ((K.unop i).len + 1)) :
    midpoint p i j ∈ cutInterval p i j := by
  have h := (intervals p i).lt j (ExtSimplex.vertex 0)
  refine mem_cutInterval_of_mem_Ioo ⟨?_, ?_⟩ <;> unfold midpoint <;> linarith

/-- If the midpoints of the first and of the last interval differ, a slab lies between them. -/
theorem midpoint_lt_and_exists_cutInterval (h : midpoint p i 0 ≠ midpoint p i (Fin.last _)) :
    midpoint p i 0 < midpoint p i (Fin.last _) ∧ ∃ j j', j ≤ j' ∧
      midpoint p i 0 ∈ cutInterval p i j ∧ midpoint p i (Fin.last _) ∈ cutInterval p i j' :=
  ⟨lt_of_le_of_ne midpoint_zero_le_last h, 0, Fin.last _, Fin.zero_le _, midpoint_mem_cutInterval _,
    midpoint_mem_cutInterval _⟩

end Cuts

section Unique

variable {k : ℕ} {M N M' N' : Unoriented.BordismB.ClosedManifold k}

section Fibres

variable {l : ℕ} {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ}
  {q : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌}

/-- An embedded closed manifold is embedded by an injective map. -/
theorem IsEmbeddedClosedManifold.injective {j : M.carrier → TotalInf (1 + l) 0}
    (h : IsEmbeddedClosedManifold q M j) : Function.Injective j := by
  obtain ⟨r, j₀, -, hinj, -, hj, -⟩ := h
  intro y z hyz
  rw [hj y, hj z] at hyz
  have h2 := Total.toInf_injective hyz
  exact hinj (Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun t => t.2.1) h2 :))

/-- Two closed manifolds embedded at one vertex are diffeomorphic, by a diffeomorphism that
commutes with the embeddings. -/
theorem IsEmbeddedClosedManifold.exists_diffeomorph {j : M.carrier → TotalInf (1 + l) 0}
    {j' : M'.carrier → TotalInf (1 + l) 0} (h : IsEmbeddedClosedManifold q M j)
    (h' : IsEmbeddedClosedManifold q M' j') :
    ∃ e : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M'.carrier, ∀ x, j' (e x) = j x := by
  obtain ⟨r, j₀, hsm, hinj, himm, hj, hr⟩ := h
  obtain ⟨r', j₀', hsm', hinj', himm', hj', hr'⟩ := h'
  have hrange : Set.range (fun x => Total.toInf ((j₀ x).1, (j₀ x).2,
        (ExtSimplex.vertex 0 : ExtSimplex 0))) =
      Set.range (fun x => Total.toInf ((j₀' x).1, (j₀' x).2,
        (ExtSimplex.vertex 0 : ExtSimplex 0))) := by
    rw [← funext hj, ← funext hj', hr, hr']
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hsm hinj himm
    hsm' hinj' himm' hrange
  exact ⟨e, fun x => by rw [hj', hj]; exact he x⟩

end Fibres

variable {d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
  {q : (((PBordGamma (1 + k) d).obj (1 : ℕ)).obj K) _⦋0⦌} {i : Fin d} {u v : ℝ}

/-- Two bordisms embedded at one vertex are diffeomorphic, by a diffeomorphism that commutes with
the embeddings. -/
theorem IsEmbeddedBordism.exists_diffeomorph {W : Unoriented.BordismB M N}
    {W' : Unoriented.BordismB M' N'} {J : W.carrier → TotalInf d 0}
    {J' : W'.carrier → TotalInf d 0} (h : IsEmbeddedBordism q i u v W J)
    (h' : IsEmbeddedBordism q i u v W' J') :
    ∃ e : W.carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ W'.carrier, ∀ x, J' (e x) = J x := by
  obtain ⟨-, r, J₀, hsm, hinj, himm, hJ, hr, -, -⟩ := h
  obtain ⟨-, r', J₀', hsm', hinj', himm', hJ', hr', -, -⟩ := h'
  have hrange : Set.range (fun x => Total.toInf ((J₀ x).1, (J₀ x).2,
        (ExtSimplex.vertex 0 : ExtSimplex 0))) =
      Set.range (fun x => Total.toInf ((J₀' x).1, (J₀' x).2,
        (ExtSimplex.vertex 0 : ExtSimplex 0))) := by
    rw [← funext hJ, ← funext hJ', hr, hr']
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hsm hinj himm
    hsm' hinj' himm' hrange
  exact ⟨e, fun x => by rw [hJ', hJ]; exact he x⟩

/-- Two bordisms embedded at one vertex by embeddings that agree on both ends have one class. -/
theorem IsEmbeddedBordism.mk_eq {W W' : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf d 0} {J' : W'.carrier → TotalInf d 0}
    (h : IsEmbeddedBordism q i u v W J) (h' : IsEmbeddedBordism q i u v W' J')
    (hin : J ∘ W.inEnd = J' ∘ W'.inEnd) (hout : J ∘ W.outEnd = J' ∘ W'.outEnd) :
    Unoriented.BordismB.Hom.mk W = Unoriented.BordismB.Hom.mk W' := by
  obtain ⟨e, he⟩ := h.exists_diffeomorph h'
  have hinj' : Function.Injective J' := by
    obtain ⟨-, r', J₀', -, hinj₀, -, hJ', -⟩ := h'
    intro x y hxy
    rw [hJ' x, hJ' y] at hxy
    have h2 := Total.toInf_injective hxy
    exact hinj₀ (Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun t => t.2.1) h2 :))
  refine Unoriented.BordismB.Hom.mk_eq_mk
    (Unoriented.BordismB.equiv_of_boundary e (fun x => hinj' ?_) fun y => hinj' ?_)
  · exact (he _).trans (congrFun hin x)
  · exact (he _).trans (congrFun hout y)

/-- Relabelling the incoming end keeps a bordism embedded. -/
theorem IsEmbeddedBordism.relabelIn {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf d 0} (h : IsEmbeddedBordism q i u v W J)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M.carrier) : IsEmbeddedBordism q i u v (W.relabelIn f) J := by
  obtain ⟨hc, r, J₀, hsm, hinj, himm, hJ, hr, hi, ho⟩ := h
  exact ⟨hc, r, J₀, hsm, hinj, himm, hJ, hr,
    ((f.toEquiv.surjective.range_comp (J ∘ W.inEnd)) :).trans hi, ho⟩

/-- Relabelling the outgoing end keeps a bordism embedded. -/
theorem IsEmbeddedBordism.relabelOut {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf d 0} (h : IsEmbeddedBordism q i u v W J)
    (g : N.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N'.carrier) : IsEmbeddedBordism q i u v (W.relabelOut g) J := by
  obtain ⟨hc, r, J₀, hsm, hinj, himm, hJ, hr, hi, ho⟩ := h
  exact ⟨hc, r, J₀, hsm, hinj, himm, hJ, hr, hi,
    ((g.symm.toEquiv.surjective.range_comp (J ∘ W.outEnd)) :).trans ho⟩

end Unique

end PBordGamma

variable {k l : ℕ} {C : Type*} [Category C]

/-- A bordism embedded in an arrow between two different midpoints gives the class of its slab. -/
theorem LoopedBord.hasSlabClass_of_isEmbeddedBordism
    {a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌}
    (hne : PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) 0 ≠
      PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) (Fin.last _))
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + l) 0}
    (hJ : PBordGamma.IsEmbeddedBordism (LoopedBord.arrowCell a) (Fin.addNat 0 l)
      (PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) 0)
      (PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) (Fin.last _)) W J) :
    LoopedBord.HasSlabClass a (J ∘ W.inEnd) (J ∘ W.outEnd) (Unoriented.BordismB.Hom.mk W) :=
  ⟨fun _ => ⟨W, J, hJ, rfl, rfl, rfl⟩, fun he => absurd he hne⟩

/-- If `F` sends the objects of the looped bordisms to fibres that `j` embeds and their arrows to
slabs between these, and `F` followed by `E` is `H`, then `E` sends closed manifolds and bordisms to
their embedded copies, as seen by `H`. -/
theorem SendsToEmbeddedCopies.of_fibres
    {F : hoCat (LoopedBord k l) ⥤ Unoriented.BordismB.ClosedManifold k}
    {E : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (LoopedBord k l) ⥤ C}
    {j : ∀ x : (LoopedBord k l).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf (1 + l) 0}
    (hj : ∀ x, PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) (F.obj (hoCat.mk x))
      (j x))
    (hslab : ∀ (x x' : (LoopedBord k l).Obj) (a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
      (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x'),
      LoopedBord.HasSlabClass a (j x) (j x') (F.map (hoCat.homOfEdge a hs ht)))
    (α : F ⋙ E ≅ H) : SendsToEmbeddedCopies k l E H := by
  choose Φ hΦ using fun (M : Unoriented.BordismB.ClosedManifold k) (x : (LoopedBord k l).Obj)
    (i : M.carrier → TotalInf (1 + l) 0)
    (hi : PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M i) =>
      hi.exists_diffeomorph (hj x)
  let iso : ∀ {M N : Unoriented.BordismB.ClosedManifold k},
      (M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier) → (M ≅ N) := fun f =>
    ⟨Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo f),
      Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo f.symm),
      Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f,
      Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f.symm⟩
  refine ⟨fun M x i hi => E.mapIso (iso (Φ M x i hi)) ≪≫ α.app (hoCat.mk x),
    fun M N f x x' a hs ht i i' hM hN hf => ?_⟩
  have key : f ≫ (iso (Φ N x' _ hN)).hom =
      (iso (Φ M x _ hM)).hom ≫ F.map (hoCat.homOfEdge a hs ht) := by
    by_cases he : PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) 0 =
        PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) (Fin.last _)
    · obtain ⟨-, φ, hφ, rfl⟩ := hf.2 he
      obtain ⟨-, ψ, hψ, hFa⟩ := (hslab x x' a hs ht).2 he
      rw [hFa]
      refine (Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq φ _).trans
        (.trans ?_ (Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq (Φ M x _ hM) ψ).symm)
      congr 2
      refine Diffeomorph.ext fun z => (hj x').injective ?_
      exact ((hΦ N x' _ hN (φ z)).trans ((congrFun hφ z).trans
        ((hΦ M x _ hM z).symm.trans (congrFun hψ _).symm)) :)
    · obtain ⟨W, J, hJ, hWi, hWo, rfl⟩ := hf.1 he
      obtain ⟨V, K, hK, hin, hout, hFV⟩ := (hslab x x' a hs ht).1 he
      rw [hFV]
      refine (Unoriented.BordismB.Hom.mk_comp_ofDiffeo W (Φ N x' _ hN)).trans
        (((hJ.relabelOut (Φ N x' _ hN)).mk_eq (hK.relabelIn (Φ M x _ hM)) ?_ ?_).trans
        (Unoriented.BordismB.Hom.ofDiffeo_comp_mk V (Φ M x _ hM)).symm)
      · funext z
        exact ((congrFun hWi z).trans ((hΦ M x _ hM z).symm.trans (congrFun hin _).symm) :)
      · funext z
        change J (W.outEnd ((Φ N x' _ hN).symm z)) = K (V.outEnd z)
        refine ((congrFun hWo _).trans ((hΦ N x' _ hN _).symm.trans ?_) :)
        rw [Diffeomorph.apply_symm_apply]
        exact (congrFun hout z).symm
  have hn := α.hom.naturality (hoCat.homOfEdge a hs ht)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← hn, Functor.comp_map, ← Category.assoc, ← E.map_comp, key, E.map_comp, Category.assoc]

/-- If `F` reads fibres and slabs off the bordisms cut along one direction and `F` followed by `E`
is `H`, then `E` sends closed manifolds and bordisms to their embedded copies, as seen by `H`. -/
theorem IsMidpointFibreFunctor.sendsToEmbeddedCopies
    {F : hoCat (OneBord k) ⥤ Unoriented.BordismB.ClosedManifold k}
    {E : Unoriented.BordismB.ClosedManifold k ⥤ C} {H : hoCat (OneBord k) ⥤ C}
    (hF : IsMidpointFibreFunctor k F) (α : F ⋙ E ≅ H) : SendsToEmbeddedCopies k 0 E H := by
  obtain ⟨j, hj, hslab⟩ := hF.exists_slab
  exact .of_fibres (l := 0) hj hslab α

/-- Sending to embedded copies is invariant under natural isomorphism. -/
theorem SendsToEmbeddedCopies.of_iso {E E' : Unoriented.BordismB.ClosedManifold k ⥤ C}
    {H : hoCat (LoopedBord k l) ⥤ C} (h : SendsToEmbeddedCopies k l E H) (φ : E ≅ E') :
    SendsToEmbeddedCopies k l E' H := by
  obtain ⟨η, hη⟩ := h
  refine ⟨fun M x j hj => (φ.app M).symm ≪≫ η M x j hj,
    fun M N f x x' a hs ht j j' hM hN hf => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← Category.assoc, φ.inv.naturality, Category.assoc, hη M N f x x' a hs ht j j' hM hN hf]

/-- A functor out of the target carries embedded copies to embedded copies. -/
theorem SendsToEmbeddedCopies.comp {E : Unoriented.BordismB.ClosedManifold k ⥤ C}
    {H : hoCat (LoopedBord k l) ⥤ C} (h : SendsToEmbeddedCopies k l E H) {D : Type*}
    [Category D] (G : C ⥤ D) {H' : hoCat (LoopedBord k l) ⥤ D} (α : H ⋙ G ≅ H') :
    SendsToEmbeddedCopies k l (E ⋙ G) H' := by
  obtain ⟨η, hη⟩ := h
  refine ⟨fun M x j hj => G.mapIso (η M x j hj) ≪≫ α.app (hoCat.mk x),
    fun M N f x x' a hs ht j j' hM hN hf => ?_⟩
  have hn := α.hom.naturality (hoCat.homOfEdge a hs ht)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, Functor.comp_map]
  rw [← hn, Functor.comp_map, ← Category.assoc, ← G.map_comp, hη M N f x x' a hs ht j j' hM hN hf,
    G.map_comp, Category.assoc]

end HigherBord

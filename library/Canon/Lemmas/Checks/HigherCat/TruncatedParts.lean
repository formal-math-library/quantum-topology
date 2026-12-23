import Canon.HigherCat.Truncation
import Canon.Lemmas.CobordismLow.ObjectPart

/-!
# Symmetric monoidal parts of a truncation

A part of a symmetric monoidal n-fold Segal space is a symmetric monoidal union of components of
its levels. Its vertices are closed under composition and products, and this characterises the
parts. So a part of the truncation to `k` directions is the truncation of a part of the whole:
of the simplices all of whose faces in the first `k` directions lie in it.

## Main results

* `Checks.DualizableDegrees.isSymmetricMonoidal_of_closed`: unions of components closed under
  composition and products are parts.
* `Checks.DualizableDegrees.exists_part_of_truncation`: parts of the truncation come from parts of
  the whole.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion exists_hom_componentInclusion)

namespace Checks.DualizableDegrees

section Reflect

variable {W W' V V' : SSet.{u}} {iW : W' ⟶ W} {iV : V' ⟶ V}

/-- A weak homotopy equivalence that restricts to one between unions of components sends no other
vertex into the second union. -/
theorem mem_range_of_isWeakEquivalence (hW : IsComponentInclusion iW) {f : W ⟶ V} {f' : W' ⟶ V'}
    (e : f' ≫ iV = iW ≫ f) (h : IsWeakEquivalence f) (h' : IsWeakEquivalence f') {w : W _⦋0⦌}
    (hw : f.app (op ⦋0⦌) w ∈ Set.range (iV.app (op ⦋0⦌))) : w ∈ Set.range (iW.app (op ⦋0⦌)) := by
  obtain ⟨v, hv⟩ := hw
  obtain ⟨c, hc⟩ := h'.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨w', rfl⟩ := c.mk_surjective
  refine (hW.mem_range_of_π₀_eq (h.bijective_mapπ₀.1 ?_)).1 ⟨w', rfl⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hv, ← SSet.mapπ₀_mk iV, ← hc, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (congrArg (fun t : W' ⟶ V => t.app (op ⦋0⦌) w') e).symm

/-- A homotopy pullback square that restricts to one of unions of components contains every vertex
of the initial corner with images in the other two. -/
theorem mem_range_of_isHomotopyPullback {X Y Z X' Y' Z' : SSet.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {iX : X' ⟶ X} {iY : Y' ⟶ Y} {iZ : Z' ⟶ Z}
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (hW : IsComponentInclusion iW) (hX : IsComponentInclusion iX)
    (hY : IsComponentInclusion iY) (hZ : IsComponentInclusion iZ)
    (ea : a' ≫ iX = iW ≫ a) (eb : b' ≫ iY = iW ≫ b) (ef : f' ≫ iZ = iX ≫ f)
    (eg : g' ≫ iZ = iY ≫ g) (h : IsHomotopyPullback a b f g) (h' : IsHomotopyPullback a' b' f' g')
    {w : W _⦋0⦌} (hwa : a.app (op ⦋0⦌) w ∈ Set.range (iX.app (op ⦋0⦌)))
    (hwb : b.app (op ⦋0⦌) w ∈ Set.range (iY.app (op ⦋0⦌))) :
    w ∈ Set.range (iW.app (op ⦋0⦌)) := by
  have := hX.kanComplex
  have := hY.kanComplex
  have := hZ.kanComplex
  refine mem_range_of_isWeakEquivalence hW (iV := hoPullback.map iX iY iZ ef eg)
    (f := hoPullback.lift h.w) (f' := hoPullback.lift h'.w) ?_ h.isWeakEquivalence_lift
    h'.isWeakEquivalence_lift ?_
  · rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ ea eb
  · let s := (hoPullback.lift h.w).app (op ⦋0⦌) w
    have hs : ∀ {T : SSet.{u}} (k : hoPullback f g ⟶ T) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
        (SSet.yonedaEquiv.symm s ≫ k).app (op ⦋0⦌) t = k.app (op ⦋0⦌) s := fun k t => by
      rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, const_app_vertex]
    obtain ⟨ψ, hψ⟩ := hX.exists_lift_hoPullback hY hZ ef eg (SSet.yonedaEquiv.symm s)
      (fun t => (hs _ t).symm ▸ (congrArg (fun k : W ⟶ X => k.app (op ⦋0⦌) w)
        (hoPullback.lift_fst h.w)).symm ▸ hwa)
      (fun t => (hs _ t).symm ▸ (congrArg (fun k : W ⟶ Y => k.app (op ⦋0⦌) w)
        (hoPullback.lift_snd h.w)).symm ▸ hwb)
    exact ⟨SSet.yonedaEquiv ψ, by rw [← SSet.yonedaEquiv_comp, hψ, Equiv.apply_symm_apply]⟩

end Reflect

variable {n : ℕ} {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {ι : D ⟶ C}

/-- The vertices of a symmetric monoidal part are closed under composition: a simplex lies in the
part when its two halves in one direction do. -/
theorem mem_range_of_halves (hC : IsSymmetricMonoidal C) (hD : IsSymmetricMonoidal D)
    (hι : ∀ r K, IsComponentInclusion ((ι.app r).app K)) (r : SegalGamma) (i : Fin n)
    (K : Fin n → SimplexCategory) (p q : ℕ) {z : (((C.obj r).slice i K) _⦋p + q⦌) _⦋0⦌}
    (hp : (((C.obj r).slice i K).map
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app (op ⦋0⦌) z ∈
        Set.range (((ι.app r).app (op ((sliceFunctor i K).obj ⦋p⦌))).app (op ⦋0⦌)))
    (hq : (((C.obj r).slice i K).map
      (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app (op ⦋0⦌) z ∈
        Set.range (((ι.app r).app (op ((sliceFunctor i K).obj ⦋q⦌))).app (op ⦋0⦌))) :
    z ∈ Set.range (((ι.app r).app (op ((sliceFunctor i K).obj ⦋p + q⦌))).app (op ⦋0⦌)) := by
  have hK := ((hC.1 r).1 i K).1
  have := hK p
  have := hK q
  have := hK 0
  exact mem_range_of_isHomotopyPullback (X := ((C.obj r).slice i K) _⦋p⦌)
    (Y := ((C.obj r).slice i K) _⦋q⦌) (Z := ((C.obj r).slice i K) _⦋0⦌)
    (hι r _) (hι r _) (hι r _) (hι r _)
    ((ι.app r).naturality _) ((ι.app r).naturality _) ((ι.app r).naturality _)
    ((ι.app r).naturality _) (((hC.1 r).1 i K).2 p q) (((hD.1 r).1 i K).2 p q) hp hq

/-- The vertices of a symmetric monoidal part are closed under products: a point of the value at
`⟨r⟩` lies in the part when its images under the Segal morphisms do. -/
theorem mem_range_of_segalMorphism (hC : IsSymmetricMonoidal C) (hD : IsSymmetricMonoidal D)
    (hι : ∀ r K, IsComponentInclusion ((ι.app r).app K)) (r : ℕ)
    (K : (Fin n → SimplexCategory)ᵒᵖ) {z : ((C.obj (r : ℕ)).obj K) _⦋0⦌}
    (hz : ∀ β, ((C.map (SegalGamma.segalMorphism r β)).app K).app (op ⦋0⦌) z ∈
      Set.range (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌))) :
    z ∈ Set.range (((ι.app (r : ℕ)).app K).app (op ⦋0⦌)) := by
  refine mem_range_of_isWeakEquivalence (hι _ K)
    (iV := Limits.Pi.map fun _ : Fin r => (ι.app (1 : ℕ)).app K) ?_ (hC.2 r K) (hD.2 r K) ?_
  · refine Limits.Pi.hom_ext _ _ fun β => ?_
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π, Limits.Pi.lift_π_assoc]
    exact congrArg (fun t => t.app K) (ι.naturality (SegalGamma.segalMorphism r β))
  · choose a ha using hz
    refine ⟨SSet.yonedaEquiv (Limits.Pi.lift fun β => SSet.yonedaEquiv.symm (a β)), ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply]
    refine Limits.Pi.hom_ext _ _ fun β => SSet.yonedaEquiv.injective ?_
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ha]
    exact (congrArg (fun k : (C.obj (r : ℕ)).obj K ⟶ (C.obj (1 : ℕ)).obj K =>
      k.app (op ⦋0⦌) z) (Limits.Pi.lift_π
        (fun β : Fin r => (C.map (SegalGamma.segalMorphism r β)).app K) β)).symm

/-- **Symmetric monoidal parts.** A union of components of a symmetric monoidal n-fold Segal space
with Kan complexes as levels is symmetric monoidal when its vertices are closed under composition
and under products. -/
theorem isSymmetricMonoidal_of_closed (hC : IsSymmetricMonoidal C)
    (kC : ∀ r K, SSet.KanComplex ((C.obj r).obj K))
    (hι : ∀ r K, IsComponentInclusion ((ι.app r).app K))
    (halves : ∀ (r : SegalGamma) (i : Fin n) (K : Fin n → SimplexCategory) (p q : ℕ)
      (z : (((C.obj r).slice i K) _⦋p + q⦌) _⦋0⦌),
      (((C.obj r).slice i K).map
        (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app (op ⦋0⦌) z ∈
          Set.range (((ι.app r).app (op ((sliceFunctor i K).obj ⦋p⦌))).app (op ⦋0⦌)) →
      (((C.obj r).slice i K).map
        (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app (op ⦋0⦌) z ∈
          Set.range (((ι.app r).app (op ((sliceFunctor i K).obj ⦋q⦌))).app (op ⦋0⦌)) →
      z ∈ Set.range (((ι.app r).app (op ((sliceFunctor i K).obj ⦋p + q⦌))).app (op ⦋0⦌)))
    (products : ∀ (r : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) (z : ((C.obj (r : ℕ)).obj K) _⦋0⦌),
      (∀ β, ((C.map (SegalGamma.segalMorphism r β)).app K).app (op ⦋0⦌) z ∈
        Set.range (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌))) →
      z ∈ Set.range (((ι.app (r : ℕ)).app K).app (op ⦋0⦌))) : IsSymmetricMonoidal D := by
  have kD : ∀ r K, SSet.KanComplex ((D.obj r).obj K) := fun r K =>
    have := kC r K
    (hι r K).kanComplex
  refine ⟨fun r => ⟨fun i K => ⟨fun l => kD r _, fun p q => ?_⟩, fun i K l => ?_⟩, fun r K => ?_⟩
  · have hK : ∀ l, SSet.KanComplex (((C.obj r).slice i K) _⦋l⦌) := fun l => kC r _
    have := hK (p + q)
    have := hK p
    have := hK q
    have := hK 0
    exact IsComponentInclusion.isHomotopyPullback (hι r _) (hι r _) (hι r _) (hι r _)
      ((ι.app r).naturality _) ((ι.app r).naturality _) ((ι.app r).naturality _)
      ((ι.app r).naturality _) (halves r i K p q) (((hC.1 r).1 i K).2 p q)
  · have := kC r (op ((freezeFunctor i K).obj (zeroIndex n)))
    have := kC r (op ((freezeFunctor i K).obj l))
    refine (hι r _).isWeakEquivalence (hι r _) (f := (C.obj r).map
      ((freezeFunctor i K).map (toZero l)).op) ((ι.app r).naturality _)
      (fun z ⟨d, hd⟩ => ?_) ((hC.1 r).2 i K l)
    let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
    have e : (freezeFunctor i K).map s ≫ (freezeFunctor i K).map (toZero l) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, show s ≫ toZero l = 𝟙 _ from
        hom_zeroIndex_ext _ _, CategoryTheory.Functor.map_id]
    refine ⟨((D.obj r).map ((freezeFunctor i K).map s).op).app (op ⦋0⦌) d, ?_⟩
    refine (congrArg (fun t : (D.obj r).obj (op ((freezeFunctor i K).obj l)) ⟶
        (C.obj r).obj (op ((freezeFunctor i K).obj (zeroIndex n))) => t.app (op ⦋0⦌) d)
      ((ι.app r).naturality ((freezeFunctor i K).map s).op)).trans ?_
    refine (congrArg (((C.obj r).map ((freezeFunctor i K).map s).op).app (op ⦋0⦌)) hd).trans ?_
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, e]
    simp
  · have := kC (r : ℕ) K
    have : ∀ _ : Fin r, SSet.KanComplex ((C.obj (1 : ℕ)).obj K) := fun _ => kC _ K
    exact IsComponentInclusion.isWeakEquivalence_pi_lift (hι (r : ℕ) K)
      (fun _ => hι (1 : ℕ) K)
      (fun β => congrArg (fun t => t.app K) (ι.naturality (SegalGamma.segalMorphism r β)))
      (products r K) (hC.2 r K)

section Index

variable {k m : ℕ}

/-- Maps between multi-indices with `m` entries `⦋0⦌` appended come from maps of multi-indices. -/
theorem exists_appendZeroFunctor_map_eq {L L' : Fin k → SimplexCategory}
    (g : (appendZeroFunctor k m).obj L ⟶ (appendZeroFunctor k m).obj L') :
    ∃ u : L ⟶ L', (appendZeroFunctor k m).map u = g := by
  have key : ∀ (j : Fin k) (F : (Fin k → SimplexCategory) ⥤ SimplexCategory),
      F = Pi.eval (fun _ => SimplexCategory) j → ∀ f : F.obj L ⟶ F.obj L', ∃ u : L j ⟶ L' j,
        ∀ v : L ⟶ L', v j = u → F.map v = f := by
    rintro j _ rfl f
    exact ⟨f, fun v hv => hv⟩
  choose u hu using fun j : Fin k => key j _ (appendZeroFunctor_comp_eval_castAdd k m j)
    (g (Fin.castAdd m j))
  refine ⟨u, funext fun i => ?_⟩
  refine Fin.addCases (fun j => hu j u rfl) (fun j => ?_) i
  have zero : ∀ (a b : SimplexCategory) (_ : b = ⦋0⦌) (f f' : a ⟶ b), f = f' := by
    rintro a _ rfl f f'
    exact SimplexCategory.isTerminalZero.hom_ext f f'
  exact zero _ _ (Functor.congr_obj (appendZeroFunctor_comp_eval_natAdd k m j) L') _ _

/-- A map of multi-indices into a simplex in one of the first `k` directions, out of a multi-index
that vanishes after these, factors through the simplex in that direction over its source. -/
theorem exists_factor_castAdd (j : Fin k) (K : Fin (k + m) → SimplexCategory)
    (L : Fin k → SimplexCategory) {b : SimplexCategory}
    (v : (appendZeroFunctor k m).obj L ⟶ (sliceFunctor (Fin.castAdd m j) K).obj b) :
    ∃ (u : L ⟶ (sliceFunctor j L).obj b)
      (τ : sliceFunctor j L ⋙ appendZeroFunctor k m ⟶ sliceFunctor (Fin.castAdd m j) K),
      (appendZeroFunctor k m).map u ≫ τ.app b = v := by
  have same : ∀ F G : SimplexCategory ⥤ SimplexCategory, F = 𝟭 _ → G = 𝟭 _ →
      ∀ (c : SimplexCategory) (f : c ⟶ G.obj b), ∃ (g : c ⟶ F.obj b) (τ : F ⟶ G),
        g ≫ τ.app b = f := by
    rintro _ _ rfl rfl c f
    exact ⟨f, 𝟙 _, Category.comp_id f⟩
  have other : ∀ (F G : SimplexCategory ⥤ SimplexCategory) (c d : SimplexCategory),
      F = (Functor.const _).obj c → G = (Functor.const _).obj d →
      ∀ f : c ⟶ G.obj b, ∃ (g : c ⟶ F.obj b) (τ : F ⟶ G), g ≫ τ.app b = f := by
    rintro _ _ c d rfl rfl f
    exact ⟨𝟙 c, (Functor.const _).map f, Category.id_comp f⟩
  have h : ∀ i : Fin (k + m), ∃ (g : (appendZeroFunctor k m).obj L i ⟶
        (appendZeroFunctor k m).obj ((sliceFunctor j L).obj b) i)
      (τ : (sliceFunctor j L ⋙ appendZeroFunctor k m) ⋙ Pi.eval (fun _ => SimplexCategory) i ⟶
        sliceFunctor (Fin.castAdd m j) K ⋙ Pi.eval (fun _ => SimplexCategory) i),
      g ≫ τ.app b = v i := by
    refine fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
    · by_cases hij : i = j
      · subst hij
        exact same ((sliceFunctor i L ⋙ appendZeroFunctor k m) ⋙ Pi.eval _ (Fin.castAdd m i))
          (sliceFunctor (Fin.castAdd m i) K ⋙ Pi.eval _ (Fin.castAdd m i))
          ((congrArg (sliceFunctor i L ⋙ ·)
            (appendZeroFunctor_comp_eval_castAdd k m i)).trans (if_pos rfl)) (if_pos rfl) _ _
      · refine other ((sliceFunctor j L ⋙ appendZeroFunctor k m) ⋙ Pi.eval _ (Fin.castAdd m i))
          (sliceFunctor (Fin.castAdd m j) K ⋙ Pi.eval _ (Fin.castAdd m i)) _ (K (Fin.castAdd m i))
          ?_ (if_neg fun h => hij (Fin.castAdd_injective _ _ h)) _
        refine (congrArg (sliceFunctor j L ⋙ ·)
          (appendZeroFunctor_comp_eval_castAdd k m i)).trans ?_
        refine (if_neg hij : sliceFunctor j L ⋙ Pi.eval _ i = _).trans ?_
        exact congrArg _ (Functor.congr_obj (appendZeroFunctor_comp_eval_castAdd k m i) L).symm
    · refine other ((sliceFunctor j L ⋙ appendZeroFunctor k m) ⋙ Pi.eval _ (Fin.natAdd k i))
        (sliceFunctor (Fin.castAdd m j) K ⋙ Pi.eval _ (Fin.natAdd k i)) _ (K (Fin.natAdd k i))
        ?_ (if_neg fun h => ?_) _
      · refine (congrArg (sliceFunctor j L ⋙ ·)
          (appendZeroFunctor_comp_eval_natAdd k m i)).trans ?_
        exact congrArg (Functor.const _).obj
          (Functor.congr_obj (appendZeroFunctor_comp_eval_natAdd k m i) L).symm
      · have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
  choose g τ hg using h
  obtain ⟨u, rfl⟩ := exists_appendZeroFunctor_map_eq g
  exact ⟨u, NatTrans.pi' τ, funext hg⟩

/-- A map of multi-indices into a simplex in one direction, out of a multi-index that vanishes in
this direction, factors through any family covering the vertices of the simplex. -/
theorem exists_factor_of_cover (i : Fin n) (K : Fin n → SimplexCategory) {b : SimplexCategory}
    {T : Type} {a : T → SimplexCategory} (f : ∀ t, a t ⟶ b)
    (hf : ∀ x : ⦋0⦌ ⟶ b, ∃ t w, w ≫ f t = x) {L : Fin n → SimplexCategory} (hL : L i = ⦋0⦌)
    (v : L ⟶ (sliceFunctor i K).obj b) : ∃ t w, w ≫ (sliceFunctor i K).map (f t) = v := by
  have hi : ∀ (c : SimplexCategory) (_ : c = ⦋0⦌) (G : SimplexCategory ⥤ SimplexCategory),
      G = 𝟭 SimplexCategory → ∀ x : c ⟶ G.obj b, ∃ t w, w ≫ G.map (f t) = x := by
    rintro _ rfl _ rfl x
    exact hf x
  obtain ⟨t, w, hw⟩ := hi _ hL (sliceFunctor i K ⋙ Pi.eval _ i) (if_pos rfl) (v i)
  have key : ∀ j, ∃ w' : L j ⟶ (sliceFunctor i K).obj (a t) j,
      w' ≫ ((sliceFunctor i K).map (f t)) j = v j := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨w, hw⟩
    · have hc : ∀ G : SimplexCategory ⥤ SimplexCategory,
          G = (Functor.const SimplexCategory).obj (K j) →
          ∀ x : L j ⟶ G.obj b, ∃ w', w' ≫ G.map (f t) = x := by
        rintro _ rfl x
        exact ⟨x, Category.comp_id x⟩
      exact hc (sliceFunctor i K ⋙ Pi.eval _ j) (if_neg hj) (v j)
  choose w' hw' using key
  exact ⟨t, w', funext hw'⟩

/-- The two halves of a simplex contain all its vertices. -/
theorem exists_vertex_in_half (p q : ℕ) (x : ⦋0⦌ ⟶ ⦋p + q⦌) :
    ∃ (t : Bool) (w : ⦋0⦌ ⟶ cond t ⦋p⦌ ⦋q⦌), w ≫ (match t with
      | true => SimplexCategory.subinterval (n := p + q) 0 p (by omega)
      | false => SimplexCategory.subinterval (n := p + q) p q le_rfl) = x := by
  let r : Fin (p + q + 1) := x.toOrderHom 0
  rcases le_or_gt r.val p with hr | hr
  · exact ⟨true, SimplexCategory.const ⦋0⦌ ⦋p⦌ ⟨r.val, Nat.lt_succ_of_le hr⟩,
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
        exact Fin.ext (Nat.add_zero _)))⟩
  · exact ⟨false, SimplexCategory.const ⦋0⦌ ⦋q⦌ ⟨r.val - p, by
        have := r.isLt
        show _ < q + 1
        omega⟩,
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
        exact Fin.ext (Nat.sub_add_cancel hr.le)))⟩

end Index

/-- **Parts of the underlying `(∞, k)`-category.** A symmetric monoidal part of the truncation of a
symmetric monoidal n-fold Segal space `A` to `k` directions is the truncation of a part of `A`: the
simplices of `A` all of whose faces in the first `k` directions lie in the part. -/
theorem exists_part_of_truncation {k m : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + m)}
    (hA : IsSymmetricMonoidal A) (kA : ∀ r K, SSet.KanComplex ((A.obj r).obj K))
    (hA' : IsSymmetricMonoidal (A ⋙ truncation k m))
    {D' : SegalGamma ⥤ NUpleSimplicialSpace.{u} k} {ι' : D' ⟶ A ⋙ truncation k m}
    (hD' : IsSymmetricMonoidal D') (hι' : ∀ r K, IsComponentInclusion ((ι'.app r).app K)) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + m)) (ι : D ⟶ A),
      (∀ r K, IsComponentInclusion ((ι.app r).app K)) ∧ IsSymmetricMonoidal D ∧
      ∀ r (L : Fin k → SimplexCategory) z,
        z ∈ Set.range (((ι.app r).app (op ((appendZeroFunctor k m).obj L))).app (op ⦋0⦌)) ↔
          z ∈ Set.range (((ι'.app r).app (op L)).app (op ⦋0⦌)) := by
  have push : ∀ (r : SegalGamma) {L L' : Fin k → SimplexCategory} (u : L' ⟶ L)
      (z : (((A ⋙ truncation k m).obj r).obj (op L)) _⦋0⦌),
      z ∈ Set.range (((ι'.app r).app (op L)).app (op ⦋0⦌)) →
      (((A ⋙ truncation k m).obj r).map u.op).app (op ⦋0⦌) z ∈
        Set.range (((ι'.app r).app (op L')).app (op ⦋0⦌)) := by
    rintro r L L' u _ ⟨d, rfl⟩
    exact ⟨((D'.obj r).map u.op).app (op ⦋0⦌) d,
      congrArg (fun t : (D'.obj r).obj (op L) ⟶ ((A ⋙ truncation k m).obj r).obj (op L') =>
        t.app (op ⦋0⦌) d) ((ι'.app r).naturality u.op)⟩
  have comp : ∀ (r : SegalGamma) {K₁ K₂ K₃ : Fin (k + m) → SimplexCategory} (g : K₃ ⟶ K₂)
      (f : K₂ ⟶ K₁) (z : ((A.obj r).obj (op K₁)) _⦋0⦌),
      ((A.obj r).map g.op).app (op ⦋0⦌) (((A.obj r).map f.op).app (op ⦋0⦌) z) =
        ((A.obj r).map (g ≫ f).op).app (op ⦋0⦌) z := fun r _ _ _ g f z => by
    rw [op_comp, Functor.map_comp]
    rfl
  obtain ⟨D, ι, hι⟩ := exists_hom_componentInclusion A
    (fun r K => {z | ∀ (L : Fin k → SimplexCategory) (v : (appendZeroFunctor k m).obj L ⟶ K.unop),
      ((A.obj r).map v.op).app (op ⦋0⦌) z ∈ Set.range (((ι'.app r).app (op L)).app (op ⦋0⦌))})
    (fun r K x y h hx L v => ((hι' r (op L)).mem_range_of_π₀_eq ((SSet.mapπ₀_mk _ x).symm.trans
      ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ y)))).1 (hx L v))
    (fun r {K K'} f z hz L v => by
      have h := hz L (v ≫ f.unop)
      rwa [op_comp, Functor.map_comp, Quiver.Hom.op_unop] at h)
    (fun {r r'} g K z hz L v => by
      obtain ⟨d, hd⟩ := hz L v
      refine ⟨((D'.map g).app (op L)).app (op ⦋0⦌) d, ?_⟩
      refine (congrArg (fun t : D'.obj r ⟶ (A ⋙ truncation k m).obj r' =>
        (t.app (op L)).app (op ⦋0⦌) d) (ι'.naturality g)).trans ?_
      refine (congrArg (((A.map g).app (op ((appendZeroFunctor k m).obj L))).app (op ⦋0⦌))
        hd).trans ?_
      exact congrArg (fun t => t.app (op ⦋0⦌) z) ((A.map g).naturality v.op))
  refine ⟨D, ι, fun r K => (hι r K).1, ?_, fun r L z => ?_⟩
  · refine isSymmetricMonoidal_of_closed hA kA (fun r K => (hι r K).1)
      (fun r i K p q z hp hq => ((hι r _).2 z).2 fun L v => ?_)
      (fun r K z hz => ((hι r K).2 z).2 fun L v => ?_)
    · induction i using Fin.addCases with
      | left j =>
        obtain ⟨u, τ, rfl⟩ := exists_factor_castAdd j K L v
        have half : ∀ {c : ℕ} (θ : ⦋c⦌ ⟶ ⦋p + q⦌),
            (((A.obj r).slice (Fin.castAdd m j) K).map θ.op).app (op ⦋0⦌) z ∈ Set.range
              (((ι.app r).app (op ((sliceFunctor (Fin.castAdd m j) K).obj ⦋c⦌))).app (op ⦋0⦌)) →
            ((((A ⋙ truncation k m).obj r).slice j L).map θ.op).app (op ⦋0⦌)
              (((A.obj r).map (τ.app ⦋p + q⦌).op).app (op ⦋0⦌) z) ∈ Set.range
                (((ι'.app r).app (op ((sliceFunctor j L).obj ⦋c⦌))).app (op ⦋0⦌)) := by
          intro c θ h
          have e := ((hι r _).2 _).1 h ((sliceFunctor j L).obj ⦋c⦌) (τ.app ⦋c⦌)
          refine (congrArg (· ∈ Set.range (((ι'.app r).app
            (op ((sliceFunctor j L).obj ⦋c⦌))).app (op ⦋0⦌))) ?_).mp e
          refine (comp r (τ.app ⦋c⦌) ((sliceFunctor (Fin.castAdd m j) K).map θ) z).trans
            (Eq.trans ?_ (comp r ((appendZeroFunctor k m).map ((sliceFunctor j L).map θ))
              (τ.app ⦋p + q⦌) z).symm)
          exact congrArg (fun t => ((A.obj r).map (Quiver.Hom.op t)).app (op ⦋0⦌) z)
            (τ.naturality θ).symm
        have h := mem_range_of_halves hA' hD' hι' r j L p q (half _ hp) (half _ hq)
        have h' := push r u _ h
        rw [op_comp, Functor.map_comp]
        exact h'
      | right i =>
        obtain ⟨t, w, rfl⟩ := exists_factor_of_cover (Fin.natAdd k i) K
          (a := fun t : Bool => cond t ⦋p⦌ ⦋q⦌) (fun t => match t with
            | true => SimplexCategory.subinterval (n := p + q) 0 p (by omega)
            | false => SimplexCategory.subinterval (n := p + q) p q le_rfl)
          (exists_vertex_in_half p q)
          (Functor.congr_obj (appendZeroFunctor_comp_eval_natAdd k m i) L) v
        refine (congrArg (· ∈ Set.range (((ι'.app r).app (op L)).app (op ⦋0⦌)))
          (comp r w _ z)).mp ?_
        match t with
        | true => exact ((hι r _).2 _).1 hp L w
        | false => exact ((hι r _).2 _).1 hq L w
    · refine mem_range_of_segalMorphism hA' hD' hι' r (op L) fun β => ?_
      refine (congrArg (· ∈ Set.range (((ι'.app (1 : ℕ)).app (op L)).app (op ⦋0⦌))) ?_).mp
        (((hι (1 : ℕ) K).2 _).1 (hz β) L v)
      exact (congrArg (fun t => t.app (op ⦋0⦌) z)
        ((A.map (SegalGamma.segalMorphism r β)).naturality v.op)).symm
  · refine ((hι r _).2 z).trans ⟨fun h => ?_, fun h L' v => ?_⟩
    · have := h L (𝟙 _)
      rwa [op_id, (A.obj r).map_id] at this
    · obtain ⟨u, rfl⟩ := exists_appendZeroFunctor_map_eq v
      exact push r u z h

end Checks.DualizableDegrees

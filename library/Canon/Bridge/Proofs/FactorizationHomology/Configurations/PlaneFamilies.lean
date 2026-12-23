/-
Tame families of morphisms of families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneHoms

/-!
# Tame paths of morphisms of families of planes

A family of morphisms of families of planes is tame when the indices are fixed and the maps of the
members and their derivatives depend continuously on the parameter and the point.

## Main definitions

* `FactorizationHomology.Bridge.IsTameFamily`
* `FactorizationHomology.Bridge.planesHomOfMaps`: the morphism with given indices and maps.
* `FactorizationHomology.Bridge.projectHom`: the morphism that keeps one member.

## Main results

* `FactorizationHomology.Bridge.exists_tamePath`: morphisms with the same indices are joined by
  tame paths.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n r : ℕ} {T : Type*} [TopologicalSpace T]

/-- A family of morphisms of families of planes with fixed indices and continuous derivatives. -/
structure IsTameFamily (φ : T → (planes.{u} l ⟶ planes.{u} n)) : Prop where
  index_eq : ∀ t t' i, Fam.Hom.index (φ t) i = Fam.Hom.index (φ t') i
  continuous_map : ∀ i, Continuous fun q : T × ℂ => planeMemberMap (φ q.1) i q.2
  continuous_fderiv : ∀ i, Continuous fun q : T × ℂ => fderiv ℝ (planeMemberMap (φ q.1) i) q.2

theorem isTameFamily_const (φ : planes.{u} l ⟶ planes.{u} n) :
    IsTameFamily fun _ : T => φ where
  index_eq _ _ _ := rfl
  continuous_map i := (isPlaneEmbedding_planeMemberMap φ i).contDiff.continuous.comp continuous_snd
  continuous_fderiv i :=
    ((isPlaneEmbedding_planeMemberMap φ i).contDiff.continuous_fderiv (by simp)).comp continuous_snd

theorem isTameFamily_toHom {H : T → PlanesEmbedding m n} (hH : IsTame H) :
    IsTameFamily fun t => (H t).toHom.{u} where
  index_eq t t' i := congrArg some (hH.index_eq t t' i)
  continuous_map := hH.continuous_map
  continuous_fderiv := hH.continuous_fderiv

theorem IsTameFamily.comp {φ : T → (planes.{u} l ⟶ planes.{u} m)}
    {ψ : T → (planes.{u} m ⟶ planes.{u} n)} (hφ : IsTameFamily φ) (hψ : IsTameFamily ψ) :
    IsTameFamily fun t => φ t ≫ ψ t := by
  have hidx : ∀ t i, Fam.Hom.index (φ t ≫ ψ t) i =
      (Fam.Hom.index (φ t) i).bind (Fam.Hom.index (ψ t)) := fun t i => Fam.Hom.index_comp _ _ i
  refine ⟨fun t t' i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hidx, hidx, hφ.index_eq t t', funext (hψ.index_eq t t')]
  all_goals rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  on_goal 1 => exact continuous_of_const fun q => isEmptyElim q.1
  on_goal 2 => exact continuous_of_const fun q => isEmptyElim q.1
  all_goals rcases hi : (Fam.Hom.index (φ t₀) i).bind (Fam.Hom.index (ψ t₀)) with _ | q
  on_goal 1 =>
    have e : ∀ t, planeMemberMap (φ t ≫ ψ t) i = id := fun t => (component_of_index_none (by
      rw [hidx, hφ.index_eq t t₀, funext (hψ.index_eq t t₀), hi])).2
    simp only [e]
    exact continuous_snd
  on_goal 2 =>
    have e : ∀ t, planeMemberMap (φ t ≫ ψ t) i = id := fun t => (component_of_index_none (by
      rw [hidx, hφ.index_eq t t₀, funext (hψ.index_eq t t₀), hi])).2
    simp only [e, fderiv_id]
    exact continuous_const
  all_goals
    obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 hi
    have e : ∀ t, planeMemberMap (φ t ≫ ψ t) i = planeMemberMap (ψ t) j ∘ planeMemberMap (φ t) i := fun t =>
      planeMemberMap_comp_of_index _ _ ((hφ.index_eq t t₀ i).trans hj)
        ((hψ.index_eq t t₀ j).trans hj')
  · simp only [e]
    exact continuous_comp_family (G := fun t => planeMemberMap (ψ t) j)
      (F := fun t => planeMemberMap (φ t) i) (hψ.continuous_map j) (hφ.continuous_map i)
  · have hd : ∀ (t : T) (z : ℂ), fderiv ℝ (planeMemberMap (ψ t) j ∘ planeMemberMap (φ t) i) z =
        (fderiv ℝ (planeMemberMap (ψ t) j) (planeMemberMap (φ t) i z)).comp
          (fderiv ℝ (planeMemberMap (φ t) i) z) := fun t z =>
      fderiv_comp z ((isPlaneEmbedding_planeMemberMap _ _).differentiable _)
        ((isPlaneEmbedding_planeMemberMap _ _).differentiable _)
    simp only [e, hd]
    exact (continuous_comp_family (G := fun t => fderiv ℝ (planeMemberMap (ψ t) j))
      (F := fun t => planeMemberMap (φ t) i) (hψ.continuous_fderiv j)
      (hφ.continuous_map i)).clm_comp (hφ.continuous_fderiv i)

theorem IsTameFamily.comp_right {T' : Type*} [TopologicalSpace T']
    {φ : T → (planes.{u} l ⟶ planes.{u} n)} (hφ : IsTameFamily φ) {a : T' → T}
    (ha : Continuous a) : IsTameFamily fun t => φ (a t) where
  index_eq _ _ := hφ.index_eq _ _
  continuous_map i :=
    Continuous.comp (g := fun q : T × ℂ => planeMemberMap (φ q.1) i q.2)
      (f := fun q : T' × ℂ => (a q.1, q.2)) (hφ.continuous_map i)
      ((ha.comp continuous_fst).prodMk continuous_snd)
  continuous_fderiv i :=
    Continuous.comp (g := fun q : T × ℂ => fderiv ℝ (planeMemberMap (φ q.1) i) q.2)
      (f := fun q : T' × ℂ => (a q.1, q.2)) (hφ.continuous_fderiv i)
      ((ha.comp continuous_fst).prodMk continuous_snd)

theorem IsTameFamily.trans {a b c : planes.{u} l ⟶ planes.{u} n} {p : Path a b} {q : Path b c}
    (hp : IsTameFamily fun t => p t) (hq : IsTameFamily fun t => q t) :
    IsTameFamily fun t => (p.trans q) t := by
  have hp' := hp.comp_right (a := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t))
    (continuous_projIcc.comp (by fun_prop))
  have hq' := hq.comp_right (a := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1))
    (continuous_projIcc.comp (by fun_prop))
  have he : ∀ t : I, (p.trans q) t = if (t : ℝ) ≤ 1 / 2
      then p (projIcc 0 1 zero_le_one (2 * t)) else q (projIcc 0 1 zero_le_one (2 * t - 1)) :=
    fun t => by
      rw [Path.trans_apply]
      split_ifs with h
      · rw [projIcc_of_mem]
      · rw [projIcc_of_mem]
  have hmid : ∀ x : I, (x : ℝ) = 1 / 2 →
      p (projIcc 0 1 zero_le_one (2 * x)) = q (projIcc 0 1 zero_le_one (2 * x - 1)) :=
    fun x hx => by
      rw [hx]
      norm_num
  have hc : Continuous fun q : I × ℂ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨fun t t' i => ?_, fun i => ?_, fun i => ?_⟩
  · have hi : ∀ s : I, Fam.Hom.index ((p.trans q) s) i = Fam.Hom.index b i := fun s => by
      rw [he]
      split_ifs
      · exact (hp.index_eq _ 1 i).trans (congrArg (Fam.Hom.index · i) p.target)
      · exact (hq.index_eq _ 0 i).trans (congrArg (Fam.Hom.index · i) q.source)
    rw [hi, hi]
  · refine ((hp'.continuous_map i).if_le (hq'.continuous_map i) hc continuous_const
      fun x hx => by rw [hmid _ hx]).congr fun x => ?_
    rw [he]
    split_ifs <;> rfl
  · refine ((hp'.continuous_fderiv i).if_le (hq'.continuous_fderiv i) hc continuous_const
      fun x hx => by rw [hmid _ hx]).congr fun x => ?_
    rw [he]
    split_ifs <;> rfl

/-- The component of `planesHomOfMaps` at a member. -/
def componentOfMap {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) :
    Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  Surface.planeHom ((ofComplex (fun _ : Fin 1 => g) (fun _ => hg) fun _ _ h => absurd h (by omega)).map 0)
    ((ofComplex (fun _ : Fin 1 => g) (fun _ => hg) fun _ _ h => absurd h (by omega)).smooth 0)
    ((ofComplex (fun _ : Fin 1 => g) (fun _ => hg) fun _ _ h => absurd h (by omega)).injective 0)
    ((ofComplex (fun _ : Fin 1 => g) (fun _ => hg) fun _ _ h => absurd h (by omega)).positive 0)

theorem planeComplexMap_componentOfMap {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) :
    planeComplexMap (componentOfMap.{u} hg) = g := by
  rw [componentOfMap, planeComplexMap_planeHom]
  funext z
  simp [ofComplex]

theorem isHom_ofMaps (f : Fin l → Option (Fin n)) {g : Fin l → ℂ → ℂ}
    (hg : ∀ i, IsPlaneEmbedding (g i))
    (ha : ∀ i i' j, i ≠ i' → f i = some j → f i' = some j → ∀ z w, g i z ≠ g i' w) :
    Fam.IsHom (X := planes.{u} l) (Y := planes.{u} n) fun i =>
      (f i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, componentOfMap.{u} (hg i)⟩ := by
  have key : ∀ (i : Fin l) (j : Fin n) (h : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      ((f i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, componentOfMap.{u} (hg i)⟩ :
        Fam.Component (planes.{u} l) (planes.{u} n) i) = Sum.inr ⟨j, h⟩ →
        f i = some j ∧ h = componentOfMap (hg i) := fun i j h e => by
    cases hf : f i with
    | none => simp [hf] at e
    | some j' =>
      simp only [hf, Option.elim_some] at e
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj e)
      exact ⟨congrArg some h1, (eq_of_heq h2).symm⟩
  refine ⟨fun i j h e => ?_, fun i i' j h h' hne e e' => ?_⟩
  · rw [(key i j h e).2]
    exact Surface.injective_forget_map_planeHom _ _ _ _
  · rw [(key i j h e).2, (key i' j h' e').2]
    refine Surface.disjoint_range_forget_map_planeHom _ _ _ _ _ _ fun p q hpq => ?_
    exact ha i i' j hne (key i j h e).1 (key i' j h' e').1 (planeCoords.symm p)
      (planeCoords.symm q) (planeCoords.injective hpq)

/-- The morphism of families of planes with given indices and maps. -/
def planesHomOfMaps (f : Fin l → Option (Fin n)) {g : Fin l → ℂ → ℂ}
    (hg : ∀ i, IsPlaneEmbedding (g i))
    (ha : ∀ i i' j, i ≠ i' → f i = some j → f i' = some j → ∀ z w, g i z ≠ g i' w) :
    planes.{u} l ⟶ planes.{u} n :=
  ⟨fun i => (f i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, componentOfMap.{u} (hg i)⟩,
    isHom_ofMaps f hg ha⟩

theorem index_planesHomOfMaps (f : Fin l → Option (Fin n)) {g : Fin l → ℂ → ℂ}
    (hg : ∀ i, IsPlaneEmbedding (g i)) (ha) (i : Fin l) :
    Fam.Hom.index (planesHomOfMaps.{u} f hg ha) i = f i := by
  rcases hf : f i with _ | j <;> simp [planesHomOfMaps, Fam.Hom.index, hf]

theorem planeMemberMap_planesHomOfMaps (f : Fin l → Option (Fin n)) {g : Fin l → ℂ → ℂ}
    (hg : ∀ i, IsPlaneEmbedding (g i)) (ha) (i : Fin l) :
    planeMemberMap (planesHomOfMaps.{u} f hg ha) i = if f i = none then id else g i := by
  rcases hf : f i with _ | j
  · simp [planesHomOfMaps, planeMemberMap, hf]
  · simp [planesHomOfMaps, planeMemberMap, hf, planeComplexMap_componentOfMap]

theorem continuous_planesHomOfMaps (f : Fin l → Option (Fin n)) {G : T → Fin l → ℂ → ℂ}
    (hG : ∀ t i, IsPlaneEmbedding (G t i))
    (ha : ∀ t i i' j, i ≠ i' → f i = some j → f i' = some j → ∀ z w, G t i z ≠ G t i' w)
    (hc : ∀ i, Continuous fun q : T × ℂ => G q.1 i q.2) :
    Continuous fun t => planesHomOfMaps.{u} f (hG t) (ha t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  rcases hf : f i with _ | j
  · exact (continuous_const (y := (Sum.inl PUnit.unit :
      Fam.Component (planes.{u} l) (planes.{u} n) i))).congr fun t => by simp
  · have h : Continuous fun t => componentOfMap.{u} (hG t i) := by
      refine Surface.continuous_planeHom _ _ _ _ ?_
      exact planeCoords.continuous.comp ((hc i).comp
        (continuous_fst.prodMk (planeCoords.symm.continuous.comp continuous_snd)))
    exact ((continuous_inr.comp (continuous_sigmaMk (i := j))).comp h).congr fun t => by simp

/-- A family with continuous maps is a path. -/
theorem exists_path_of_maps {φ : I → (planes.{u} l ⟶ planes.{u} n)}
    (hi : ∀ t i, Fam.Hom.index (φ t) i = Fam.Hom.index (φ 0) i)
    (hc : ∀ i, Continuous fun q : I × ℂ => planeMemberMap (φ q.1) i q.2) : Continuous φ := by
  refine (continuous_planesHomOfMaps (Fam.Hom.index (φ 0))
    (fun t i => isPlaneEmbedding_planeMemberMap (φ t) i) (fun t i i' j hne h h' =>
      planeMemberMap_ne hne ((hi t i).trans h) ((hi t i').trans h')) hc).congr fun t => ?_
  refine planes_hom_ext (fun i => ?_) fun i => ?_
  · rw [index_planesHomOfMaps]
    exact (hi t i).symm
  · rw [planeMemberMap_planesHomOfMaps]
    split_ifs with h
    · exact (component_of_index_none ((hi t i).trans h)).2.symm
    · rfl

/-- The morphism that keeps the member `j` alone. -/
abbrev projectHom (j : Fin n) : planes.{u} n ⟶ planes.{u} 1 :=
  keepHom fun _ : Fin 1 => j

theorem index_projectHom (j : Fin n) (i : Fin n) :
    Fam.Hom.index (projectHom.{u} j) i = if i = j then some 0 else none := by
  split_ifs with h
  · subst h
    exact (index_keepHom (ι := fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _) 0).1
  · exact (index_keepHom_of_notMem fun _ e => h e.symm).1

theorem planeMemberMap_projectHom (j : Fin n) (i : Fin n) :
    planeMemberMap (projectHom.{u} j) i = id := by
  by_cases h : i = j
  · subst h
    exact (index_keepHom (ι := fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _) 0).2
  · exact (index_keepHom_of_notMem fun _ e => h e.symm).2

theorem index_comp_projectHom (φ : planes.{u} l ⟶ planes.{u} n) (j : Fin n) (i : Fin l) :
    Fam.Hom.index (φ ≫ projectHom j) i =
      if Fam.Hom.index φ i = some j then some 0 else none := by
  refine (Fam.Hom.index_comp φ (projectHom j) i).trans ?_
  rcases h : Fam.Hom.index φ i with _ | j'
  · simp
  · show Fam.Hom.index (projectHom j) j' = _
    simp only [index_projectHom, Option.some.injEq]

theorem planeMemberMap_comp_projectHom (φ : planes.{u} l ⟶ planes.{u} n) {j : Fin n} {i : Fin l}
    (h : Fam.Hom.index φ i = some j) : planeMemberMap (φ ≫ projectHom j) i = planeMemberMap φ i := by
  rw [planeMemberMap_comp_of_index _ _ h (q := 0) (by rw [index_projectHom, if_pos rfl]),
    planeMemberMap_projectHom, Function.id_comp]

/-- Morphisms to one plane with the same indices are joined by a tame path. -/
theorem exists_tamePath_one (φ ψ : planes.{u} l ⟶ planes.{u} 1)
    (h : ∀ i, Fam.Hom.index φ i = Fam.Hom.index ψ i) :
    ∃ p : Path φ ψ, IsTameFamily fun t => p t := by
  classical
  let S : Finset (Fin l) := Finset.univ.filter fun i => Fam.Hom.index φ i = some 0
  let ι : Fin S.card → Fin l := S.orderEmbOfFin rfl
  have hι : Function.Injective ι := (S.orderEmbOfFin rfl).injective
  have hin : ∀ j, Fam.Hom.index φ (ι j) = some 0 := fun j =>
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl j)).2
  have hout : ∀ i, (∀ j, ι j ≠ i) → Fam.Hom.index φ i = none := fun i hi => by
    by_contra hne
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hne
    have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i,
      hq.trans (congrArg some (Subsingleton.elim _ _))⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact hi j hj
  obtain ⟨e, -, he⟩ := exists_keepHom_comp φ hι hin hout
  obtain ⟨e', -, he'⟩ := exists_keepHom_comp ψ hι (fun j => (h _).symm.trans (hin j))
    fun i hi => (h _).symm.trans (hout i hi)
  obtain ⟨H, hH, h0, h1⟩ := tameJoined e e'
  have htame := (isTameFamily_const (T := I) (keepHom.{u} ι)).comp (isTameFamily_toHom hH)
  exact ⟨⟨⟨fun t => keepHom ι ≫ (H t).toHom,
    exists_path_of_maps (fun t i => htame.index_eq t 0 i) htame.continuous_map⟩,
    by show keepHom ι ≫ (H 0).toHom = φ; rw [h0, ← he],
    by show keepHom ι ≫ (H 1).toHom = ψ; rw [h1, ← he']⟩, htame⟩

/-- Morphisms of families of planes with the same indices are joined by a tame path. -/
theorem exists_tamePath (φ ψ : planes.{u} l ⟶ planes.{u} n)
    (h : ∀ i, Fam.Hom.index φ i = Fam.Hom.index ψ i) :
    ∃ p : Path φ ψ, IsTameFamily fun t => p t := by
  classical
  choose p hp using fun j : Fin n => exists_tamePath_one (φ ≫ projectHom j) (ψ ≫ projectHom j)
    fun i => by rw [index_comp_projectHom, index_comp_projectHom, h]
  set f := Fam.Hom.index φ
  let G : I → Fin l → ℂ → ℂ := fun t i => (f i).elim id fun j => planeMemberMap (p j t) i
  have hidx : ∀ j (t : I) i, f i = some j → Fam.Hom.index (p j t) i = some 0 := fun j t i e => by
    rw [(hp j).index_eq t 0 i, (p j).source, index_comp_projectHom, if_pos e]
  have hG : ∀ t i, IsPlaneEmbedding (G t i) := fun t i => by
    rcases e : f i with _ | j
    · simpa [G, e] using isPlaneEmbedding_id
    · simpa [G, e] using isPlaneEmbedding_planeMemberMap (p j t) i
  have ha : ∀ t i i' j, i ≠ i' → f i = some j → f i' = some j →
      ∀ z w, G t i z ≠ G t i' w := fun t i i' j hne e e' z w => by
    simp only [G, e, e', Option.elim_some]
    exact planeMemberMap_ne hne (hidx j t i e) (hidx j t i' e') z w
  let γ : I → (planes.{u} l ⟶ planes.{u} n) := fun t => planesHomOfMaps f (hG t) (ha t)
  have hm : ∀ t i, planeMemberMap (γ t) i = G t i := fun t i => by
    simp only [γ, planeMemberMap_planesHomOfMaps]
    split_ifs with e
    · simp [G, e]
    · rfl
  have htame : IsTameFamily γ := by
    refine ⟨fun t t' i => by simp [γ, index_planesHomOfMaps], fun i => ?_, fun i => ?_⟩
    all_goals simp only [hm]; rcases e : f i with _ | j
    · simpa [G, e] using continuous_snd
    · simpa [G, e] using (hp j).continuous_map i
    · simpa [G, e, fderiv_id] using continuous_const
    · simpa [G, e] using (hp j).continuous_fderiv i
  have hend : ∀ (t : I) (χ : planes.{u} l ⟶ planes.{u} n),
      (∀ i, Fam.Hom.index χ i = f i) → (∀ j, p j t = χ ≫ projectHom j) → γ t = χ :=
    fun t χ hχ hpt => planes_hom_ext (fun i => by rw [index_planesHomOfMaps, hχ])
      fun i => by
        rw [hm]
        rcases e : f i with _ | j
        · simpa [G, e] using (component_of_index_none ((hχ i).trans e)).2.symm
        · simp [G, e, hpt, planeMemberMap_comp_projectHom χ ((hχ i).trans e)]
  exact ⟨⟨⟨γ, exists_path_of_maps (fun t i => htame.index_eq t 0 i) htame.continuous_map⟩,
    hend 0 φ (fun _ => rfl) fun j => (p j).source,
    hend 1 ψ (fun i => (h i).symm) fun j => (p j).target⟩, htame⟩

end FactorizationHomology.Bridge

end

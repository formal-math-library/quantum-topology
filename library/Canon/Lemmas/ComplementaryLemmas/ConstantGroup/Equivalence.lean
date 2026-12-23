import Canon.AlgebraicGeometry.Stack.BunG.ConstantGroup

/-!
# Bundles under a constant group scheme

Every torsor under a group scheme `G` on a scheme over `X` is a torsor under the constant group
scheme `X ×_S G`. So the families of bundles on `X` under `X ×_S G` are the families of torsors
under `G`.

## Main results

* `ComplementaryLemmas.ConstantGroup.exists_toBun_torsor_iso`: each torsor under `G` on `X ×_S T` comes
  from a torsor under the constant group scheme.
* `ComplementaryLemmas.ConstantGroup.isEquivalence_toBun`: the two categories of families are equivalent.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace ComplementaryLemmas.ConstantGroup

/-- An action on points that is unital, associative and natural is an action. -/
abbrev modObjOfPoints {C : Type*} [Category C] [CartesianMonoidalCategory C] {M Z : C} [MonObj M]
    (smul : M ⊗ Z ⟶ Z) (one_smul : ∀ {T : C} (z : T ⟶ Z), lift 1 z ≫ smul = z)
    (mul_smul : ∀ {T : C} (g h : T ⟶ M) (z : T ⟶ Z),
      lift (g * h) z ≫ smul = lift g (lift h z ≫ smul) ≫ smul) : ModObj M Z where
  smul := smul
  one_smul := by
    have e : η ▷ Z = lift (1 : 𝟙_ C ⊗ Z ⟶ M) (snd _ _) := by
      ext
      · rw [whiskerRight_fst, lift_fst, Hom.one_def, toUnit_unique (fst (𝟙_ C) Z) (toUnit _)]
      · simp
    exact ((congrArg (· ≫ smul) e).trans (one_smul _)).trans (leftUnitor_hom _).symm
  mul_smul := by
    have e : μ ▷ Z = lift ((fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _)) (snd (M ⊗ M) Z) := by
      rw [← MonObj.comp_mul, Hom.mul_def]
      ext <;> simp
    have e' : (α_ M M Z).hom ≫ M ◁ smul = lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ smul) := by
      rw [← lift_whiskerLeft]
      congr 1
      ext <;> simp
    exact ((congrArg (· ≫ smul) e).trans (mul_smul _ _ _)).trans
      ((congrArg (· ≫ smul) e'.symm).trans (Category.assoc _ _ _))

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X S G : Scheme.{u}} {p : X ⟶ S} {f : G ⟶ S}

/-- A map over `S` between schemes over `X` that is compatible with maps over `X` to a scheme is a
map over `X`. -/
theorem exists_map_eq {A B Y : Over X} (u : (Over.map p).obj A ⟶ (Over.map p).obj B) {ρ : A ⟶ Y}
    {π : B ⟶ Y} (h : u ≫ (Over.map p).map π = (Over.map p).map ρ) :
    ∃ v : A ⟶ B, (Over.map p).map v = u := by
  have h' : u.left ≫ π.left = ρ.left := congrArg Over.Hom.left h
  exact ⟨Over.homMk u.left (by rw [← Over.w π, ← Over.w ρ, ← h', Category.assoc]), rfl⟩

/-- Maps over `X` are determined by the maps over `S`. -/
theorem map_injective {A B : Over X} {u v : A ⟶ B} (h : (Over.map p).map u = (Over.map p).map v) :
    u = v :=
  Over.OverMorphism.ext (congrArg Over.Hom.left h :)

/-- Every map to `X ×_S G` over `X` comes from one map to `G` over `S`. -/
theorem bijective_point (T : Over X) :
    Function.Bijective (point p f : ((Over.map p).obj T ⟶ Over.mk f) → _) :=
  (funext fun g => point_eq p f g :
    point p f = (Over.mapPullbackAdj p).homEquiv T (Over.mk f)) ▸ Equiv.bijective _

variable [GrpObj (Over.mk f)]

/-- Inverses go to inverses. -/
theorem point_inv {T : Over X} (g : (Over.map p).obj T ⟶ Over.mk f) :
    point p f g⁻¹ = (point p f g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← point_mul, inv_mul_cancel, point_one])

section Torsor

variable {Y Z : Over X} {π : Z ⟶ Y} (a : GrpObj.RightAction (Over.mk f) ((Over.map p).obj Z))
  (ha : a.act ≫ (Over.map p).map π = fst _ _ ≫ (Over.map p).map π)

include ha in
/-- An action of `G` on the right that preserves the fibres over `Y` is an action of `X ×_S G` on
the left. -/
theorem exists_modObj : ∃ _ : ModObj (Over.mk (pullback.snd f p)) Z, rightAct p f Z = a.act := by
  obtain ⟨c₀, hc₀⟩ := (bijective_point _).2 (fst (Over.mk (pullback.snd f p)) Z)
  obtain ⟨smul, hs⟩ := exists_map_eq (lift ((Over.map p).map (snd _ Z)) c₀⁻¹ ≫ a.act)
    (ρ := snd _ Z ≫ π) (π := π) (by rw [Category.assoc, ha, lift_fst_assoc, Functor.map_comp])
  have key {T : Over X} (c : (Over.map p).obj T ⟶ Over.mk f) (z : T ⟶ Z) :
      (Over.map p).map (lift (point p f c) z ≫ smul) = lift ((Over.map p).map z) c⁻¹ ≫ a.act := by
    have hc : (Over.map p).map (lift (point p f c) z) ≫ c₀ = c := (bijective_point T).1 (by
      rw [← comp_point, hc₀, lift_fst])
    rw [Functor.map_comp, hs, comp_lift_assoc, ← Functor.map_comp, lift_snd, GrpObj.comp_inv, hc]
  let _ : ModObj (Over.mk (pullback.snd f p)) Z := modObjOfPoints smul
    (fun {T} z => map_injective (p := p) (by
      rw [← point_one p f, key, inv_one, a.act_one_point]))
    (fun {T} g h z => map_injective (p := p) (by
      obtain ⟨c, rfl⟩ := (bijective_point T).2 g
      obtain ⟨d, rfl⟩ := (bijective_point T).2 h
      rw [← point_mul, key, key, key, mul_inv_rev, a.act_mul]))
  refine ⟨inferInstance, ?_⟩
  have h {T : Over S} (z : T ⟶ (Over.map p).obj Z) :
      ∀ g : T ⟶ Over.mk f, lift z g ≫ rightAct p f Z = lift z g ≫ a.act := by
    induction z using map_induction with
    | h T z =>
      intro g
      rw [lift_rightAct, ← point_inv, Hom.smul_def]
      exact (key g⁻¹ z).trans (by rw [inv_inv])
  simpa using h (fst _ _) (snd _ _)

/-- The left action in terms of the right action, on points. -/
theorem map_smul [ModObj (Over.mk (pullback.snd f p)) Z] {T : Over X}
    (c : (Over.map p).obj T ⟶ Over.mk f) (z : T ⟶ Z) :
    (Over.map p).map (point p f c • z) = lift ((Over.map p).map z) c⁻¹ ≫ rightAct p f Z := by
  rw [lift_rightAct, point_inv, inv_inv]

/-- **Every torsor under `G` is a torsor under the constant group scheme.** -/
theorem exists_toSchemeTorsor_iso (Q : SchemeTorsor (Over.mk f) ((Over.map p).obj Y)) :
    ∃ P : Scheme.Torsor (Over.mk (pullback.snd f p)) Y, Nonempty (toSchemeTorsor P ≅ Q) := by
  obtain ⟨tot, proj, a, ha, hQ, h₁, h₂, h₃⟩ := Q
  induction proj using map_induction with
  | h Z π =>
    obtain ⟨_, hr⟩ := exists_modObj a ha
    have hs {T : Over X} (c : (Over.map p).obj T ⟶ Over.mk f) (z : T ⟶ Z) :
        (Over.map p).map (point p f c • z) = lift ((Over.map p).map z) c⁻¹ ≫ a.act := by
      rw [map_smul, hr]
    have hπ : ModObj.smul (M := Over.mk (pullback.snd f p)) (X := Z) ≫ π = snd _ Z ≫ π := by
      obtain ⟨c, hc⟩ := (bijective_point _).2 (fst (Over.mk (pullback.snd f p)) Z)
      have h := hs c (snd _ Z)
      rw [hc, Hom.smul_def, lift_fst_snd, Category.id_comp] at h
      refine map_injective (p := p) ?_
      rw [Functor.map_comp, h, Category.assoc, ha, lift_fst_assoc, Functor.map_comp]
    have hP : IsPullback (ModObj.smul (M := Over.mk (pullback.snd f p)) (X := Z)) (snd _ Z)
        π π := by
      refine isPullback_of_existsUnique hπ fun {T} s t h => ?_
      have h' := congrArg (Over.map p).map h
      rw [Functor.map_comp, Functor.map_comp] at h'
      obtain ⟨m, hm⟩ : ∃ m, m = hQ.lift _ _ h' := ⟨_, rfl⟩
      have hd : lift ((Over.map p).map t) (m ≫ snd _ _) = m :=
        CartesianMonoidalCategory.hom_ext _ _
          ((lift_fst _ _).trans (hm ▸ (hQ.lift_snd _ _ _).symm)) (lift_snd _ _)
      refine ⟨lift (point p f (m ≫ snd _ _)⁻¹) t, ⟨map_injective (p := p) ?_, lift_snd _ _⟩,
        fun l hl => ?_⟩
      · rw [← Hom.smul_def, hs, inv_inv, hd, hm, hQ.lift_fst]
      · obtain ⟨c, hc⟩ := (bijective_point T).2 (l ≫ fst _ _)
        obtain rfl : l = lift (point p f c) t :=
          CartesianMonoidalCategory.hom_ext _ _ (hc.symm.trans (lift_fst _ _).symm)
            (hl.2.trans (lift_snd _ _).symm)
        have h₂ : lift ((Over.map p).map t) c⁻¹ = m := hm ▸ hQ.hom_ext
          (by rw [hQ.lift_fst, ← hs, Hom.smul_def, hl.1]) (by rw [hQ.lift_snd, lift_fst])
        rw [← h₂, lift_snd, inv_inv]
    have : IsIso (pullback.lift _ _ hπ) := inferInstanceAs (IsIso hP.isoPullback.hom)
    let Q : SchemeTorsor (Over.mk f) ((Over.map p).obj Y) := ⟨_, _, a, ha, hQ, h₁, h₂, h₃⟩
    let P : Scheme.Torsor (Over.mk (pullback.snd f p)) Y := ⟨Z, π, hπ, this, h₁, h₂, h₃⟩
    have hPQ : (toSchemeTorsor P).act = Q.act := hr
    exact ⟨P, ⟨SchemeTorsor.isoMk (Iso.refl _) (Category.id_comp _)
      ((congrArg (· ≫ 𝟙 Q.tot) hPQ).trans (SchemeTorsor.id_act Q))⟩⟩

end Torsor

section Bun

variable {a b : Bun p (Over.mk (pullback.snd f p))}

/-- A map of torsors under `G` over a map of schemes over `X` is a map of torsors under the constant
group scheme. -/
theorem exists_mapOver_hom_eq {t : a.base ⟶ b.base}
    (m : SchemeTorsor.MapOver ((Over.map p).map ((Over.pullback p).map t))
      (toSchemeTorsor a.torsor) (toSchemeTorsor b.torsor)) :
    ∃ h : a ⟶ b, Bun.Hom.base h = t ∧ (mapOver h).hom = m.hom := by
  let r := a.torsor.proj ≫ (Over.pullback p).map t
  have hr : (Over.map p).map r = _ := (Over.map p).map_comp a.torsor.proj ((Over.pullback p).map t)
  obtain ⟨v, hv⟩ : ∃ v : a.torsor.tot ⟶ b.torsor.tot, (Over.map p).map v = m.hom :=
    exists_map_eq m.hom (m.isPullback.w.trans hr.symm)
  have ha : rightAct p f a.torsor.tot ≫ (Over.map p).map v =
      lift (fst _ _ ≫ (Over.map p).map v) (snd _ _) ≫ rightAct p f b.torsor.tot :=
    hv ▸ m.act_hom
  have hm : IsModHom (Over.mk (pullback.snd f p)) v := ⟨by
    obtain ⟨c, hc⟩ := (bijective_point _).2 (fst (Over.mk (pullback.snd f p)) a.torsor.tot)
    have h := map_smul c (snd _ _) =≫ (Over.map p).map v
    rw [Category.assoc, ha, comp_lift_assoc, lift_fst_assoc, lift_snd, ← Functor.map_comp,
      ← Functor.map_comp, ← map_smul] at h
    have h' := map_injective h
    rw [hc, Hom.smul_def, lift_fst_snd, Category.id_comp, Hom.smul_def] at h'
    exact h'.trans (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (whiskerLeft_fst _ _).symm)
      ((lift_snd _ _).trans (whiskerLeft_snd _ _).symm)))⟩
  have hp : IsPullback v a.torsor.proj b.torsor.proj ((Over.pullback p).map t) := by
    have h := m.isPullback.map (Over.forget S)
    rw [← hv] at h
    exact .of_map (Over.forget X) (map_injective (p := p) (((Over.map p).map_comp _ _).trans
      ((congrArg (· ≫ _) hv).trans (m.isPullback.w.trans hr.symm)))) h
  exact ⟨{ base := t, tot := v, isPullback := hp }, rfl, hv⟩

instance isIso_swap (T : Over S) : IsIso (swap p T) :=
  have : IsIso ((Over.forget S).map (swap p T)) :=
    inferInstanceAs (IsIso (pullbackSymmetry p T.hom).hom)
  isIso_of_reflects_iso _ (Over.forget S)

/-- The total space of the family of torsors under `G` is that of the bundle. -/
def totIso (a : Bun p (Over.mk (pullback.snd f p))) :
    ((toBun p f).obj a).torsor.tot ≅ (Over.map p).obj a.torsor.tot :=
  @asIso _ _ _ _ ((toSchemeTorsor a.torsor).pullbackFst (swap p a.base))
    ((toSchemeTorsor a.torsor).isPullback_pullbackFst (swap p a.base)).isIso_fst_of_isIso

theorem toBun_map_hom (h : a ⟶ b) : ((toBun p f).map h).map.hom ≫ (totIso b).hom =
    (totIso a).hom ≫ (Over.map p).map (Bun.Hom.tot h) :=
  SchemeTorsor.MapOver.restrict_hom_fst (mapOver h) _ (swap_comp (Bun.Hom.base h))

/-- Maps of bundles are the maps of the families of torsors under `G`. -/
theorem bijective_toBun_map :
    Function.Bijective ((toBun p f).map : (a ⟶ b) → _) := by
  refine ⟨fun h h' e => ?_, fun m => ?_⟩
  · have h₁ := toBun_map_hom h
    rw [e, toBun_map_hom, cancel_epi] at h₁
    exact Bun.Hom.ext (congrArg ClassicalLanglands.Bun.Hom.base e) (map_injective h₁.symm)
  · let A := toSchemeTorsor a.torsor
    let B := toSchemeTorsor b.torsor
    let j : SchemeTorsor.MapOver (inv (swap p a.base)) A (A.pullback (swap p a.base)) :=
      (SchemeTorsor.MapOver.ofPullback A (swap p a.base)).lift (.idMap A rfl) _
        (IsIso.inv_hom_id _)
    let t : a.base ⟶ b.base := m.base
    let m' : SchemeTorsor.MapOver (Over.mk p ◁ t) (A.pullback (swap p a.base))
      (B.pullback (swap p b.base)) := m.map
    let n : SchemeTorsor.MapOver ((Over.map p).map ((Over.pullback p).map t)) A B :=
      j.compOver (m'.comp (.ofPullback B (swap p b.base))) ((IsIso.inv_comp_eq _).2 (swap_comp t))
    obtain ⟨h, h₁, h₂⟩ := exists_mapOver_hom_eq n
    refine ⟨h, ClassicalLanglands.Bun.Hom.ext' h₁ ((cancel_mono (totIso b).hom).1 ?_)⟩
    have hj : j.hom = (totIso a).inv :=
      (totIso a).comp_hom_eq_id.1 (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)
    exact (toBun_map_hom h).trans (((totIso a).eq_inv_comp).1
      (h₂.trans (congrArg (· ≫ m.map.hom ≫ (totIso b).hom) hj)))

/-- Isomorphic torsors are isomorphic families. -/
def bunIso {C H T : Over S} [GrpObj H] {P Q : SchemeTorsor H (C ⊗ T)} (e : P ≅ Q) :
    (⟨T, P⟩ : ClassicalLanglands.Bun C H) ≅ ⟨T, Q⟩ where
  hom := ⟨𝟙 T, (SchemeTorsor.MapOver.ofIso e).compOver (.idMap Q rfl) (by simp)⟩
  inv := ⟨𝟙 T, (SchemeTorsor.MapOver.ofIso e.symm).compOver (.idMap P rfl) (by simp)⟩
  hom_inv_id := ClassicalLanglands.Bun.Hom.ext' (Category.comp_id _) (by
    change (e.hom.hom ≫ 𝟙 _) ≫ e.inv.hom ≫ 𝟙 _ = 𝟙 P.tot
    rw [Category.comp_id, Category.comp_id, ← SchemeTorsor.comp_hom, e.hom_inv_id,
      SchemeTorsor.id_hom])
  inv_hom_id := ClassicalLanglands.Bun.Hom.ext' (Category.comp_id _) (by
    change (e.inv.hom ≫ 𝟙 _) ≫ e.hom.hom ≫ 𝟙 _ = 𝟙 Q.tot
    rw [Category.comp_id, Category.comp_id, ← SchemeTorsor.comp_hom, e.inv_hom_id,
      SchemeTorsor.id_hom])

/-- **Every family of torsors under `G` is a family of bundles** under the constant group scheme. -/
theorem exists_toBun_torsor_iso {T : Over S} (Q : SchemeTorsor (Over.mk f) (Over.mk p ⊗ T)) :
    ∃ P : Scheme.Torsor (Over.mk (pullback.snd f p)) ((Over.pullback p).obj T),
      Nonempty (((toBun p f).obj ⟨T, P⟩).torsor ≅ Q) := by
  obtain ⟨P, ⟨e⟩⟩ := exists_toSchemeTorsor_iso (Q.pullback (inv (swap p T)))
  exact ⟨P, ⟨((SchemeTorsor.MapOver.ofPullback _ (swap p T)).comp
    ((SchemeTorsor.MapOver.ofIso e).comp (.ofPullback Q _))).toIso (by simp)⟩⟩

variable (p f) in
/-- **The families of bundles under the constant group scheme** `X ×_S G` are the families of
torsors under `G`. -/
theorem isEquivalence_toBun : (toBun p f).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => bijective_toBun_map.1 h⟩
  full := ⟨fun {_ _} => bijective_toBun_map.2⟩
  essSurj := ⟨fun b => by
    obtain ⟨P, ⟨e⟩⟩ := exists_toBun_torsor_iso b.torsor
    exact ⟨⟨b.base, P⟩, ⟨bunIso e⟩⟩⟩

end Bun

end ComplementaryLemmas.ConstantGroup
